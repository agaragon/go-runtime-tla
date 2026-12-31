------------------------------- MODULE ExtraM --------------------------------
(* Linux, macOS and the BSDs with cgo: a thread created by C calls Go, returns
   to C and calls again. While running Go it can receive preemption signals.

   Code described: golang/go @ 371ba8d4, src/runtime
     cgocall.go      cgocallbackg 342-415
     proc.go         preemptone 7028, reentersyscall 4835
     signal_unix.go  preemptM 373, doSigPreempt 342, sigtrampgo 441-470
   Operating system: tgkill leaves the signal pending; the kernel delivers it at
   any later instruction of the thread, in Go or in C.                     *)
EXTENDS Naturals

CONSTANT Variant    \* "current" or "fixed"

VARIABLES
  tpc,        \* where the thread is (see below)
  inC,        \* m.isExtraInC
  gst, scan,  \* goroutine status and the _Gscan bit
  signal,     \* signal pending in the kernel
  pending,    \* m.signalPending
  kpc,        \* the preempting side (STW, GC, sysmon)
  stopped     \* the loop was interrupted
vars == <<tpc, inC, gst, scan, signal, pending, kpc, stopped>>

\* tpc: "c" -> "enter1" -> "enter2" -> "go" -> ("loop") -> "exit1" -> "exit2" -> "c"
Init == /\ tpc = "c" /\ inC = TRUE /\ gst = "syscall" /\ scan = FALSE
        /\ signal = FALSE /\ pending = FALSE /\ kpc = "k0" /\ stopped = FALSE

\* ---- the thread ----
Call == /\ tpc = "c" /\ tpc' = "enter1"
        /\ UNCHANGED <<inC, gst, scan, signal, pending, kpc, stopped>>
ExitSyscall == /\ tpc = "enter1" /\ ~scan /\ gst' = "running" /\ tpc' = "enter2"
               /\ UNCHANGED <<inC, scan, signal, pending, kpc, stopped>>
EnterGo == /\ tpc = "enter2" /\ inC' = FALSE /\ tpc' = "go"             \* line 381
           /\ UNCHANGED <<gst, scan, signal, pending, kpc, stopped>>
\* The Go code finishes soon, or enters a loop with no calls
Finish == /\ tpc = "go" /\ tpc' = "exit1"
          /\ UNCHANGED <<inC, gst, scan, signal, pending, kpc, stopped>>
EnterLoop == /\ tpc = "go" /\ tpc' = "loop" /\ stopped' = FALSE
             /\ UNCHANGED <<inC, gst, scan, signal, pending, kpc>>
LeaveLoop == /\ tpc = "loop" /\ stopped /\ tpc' = "exit1"
             /\ UNCHANGED <<inC, gst, scan, signal, pending, kpc, stopped>>
MarkC == /\ tpc = "exit1" /\ inC' = TRUE /\ tpc' = "exit2"              \* line 399
         /\ UNCHANGED <<gst, scan, signal, pending, kpc, stopped>>
EnterSyscall == /\ tpc = "exit2" /\ ~scan /\ gst' = "syscall" /\ tpc' = "c"
                /\ UNCHANGED <<inC, scan, signal, pending, kpc, stopped>>

\* ---- the kernel delivers the signal: sigtrampgo ----
Deliver ==
  /\ signal /\ signal' = FALSE
  /\ IF inC
       THEN /\ pending' = IF Variant = "fixed" THEN FALSE ELSE pending
            /\ UNCHANGED stopped                                        \* return
       ELSE /\ pending' = FALSE                                         \* doSigPreempt
            /\ stopped' = (stopped \/ tpc = "loop")
  /\ UNCHANGED <<tpc, inC, gst, scan, kpc>>

\* ---- preemptone + preemptM, repeated until the world stops ----
K0 == /\ kpc = "k0" /\ gst = "running" /\ ~scan /\ scan' = TRUE /\ kpc' = "k1"
      /\ UNCHANGED <<tpc, inC, gst, signal, pending, stopped>>
K1 == /\ kpc = "k1" /\ scan' = FALSE /\ kpc' = "k2"
      /\ UNCHANGED <<tpc, inC, gst, signal, pending, stopped>>
K2 == /\ kpc = "k2" /\ kpc' = IF pending THEN "k0" ELSE "k3"
      /\ pending' = TRUE                                                \* CAS(0, 1)
      /\ UNCHANGED <<tpc, inC, gst, scan, signal, stopped>>
K3 == /\ kpc = "k3" /\ signal' = TRUE /\ kpc' = "k0"                     \* tgkill
      /\ UNCHANGED <<tpc, inC, gst, scan, pending, stopped>>

T == ExitSyscall \/ EnterGo \/ LeaveLoop \/ MarkC \/ EnterSyscall
K == K0 \/ K1 \/ K2 \/ K3
Next == Call \/ Finish \/ EnterLoop \/ T \/ Deliver \/ K
Spec == Init /\ [][Next]_vars /\ WF_vars(T) /\ WF_vars(Deliver) /\ WF_vars(K)

\* A loop with no calls is always eventually interrupted
LoopInterrupted == (tpc = "loop") ~> stopped
\* If signalPending is 1, a signal really is on its way
PendingIsTruthful == pending => (signal \/ kpc = "k3")
=============================================================================
