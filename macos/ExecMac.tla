------------------------------- MODULE ExecMac -------------------------------
(* macOS: preemption signals, exiting threads and syscall.Exec.

   On macOS, a signal pending during execve can kill the new program (issue
   41702). So the runtime counts signals sent and not yet received, and
   syscall.Exec waits for the count to reach zero.

   Code described: golang/go @ 371ba8d4, src/runtime
     signal_unix.go  preemptM 373, doSigPreempt 342
     proc.go         mexit 2060 (count adjustment: 2151-2157)
                     syscall_runtime_BeforeExec 5390
   Operating system: pthread_kill only delivers to a live thread; a blocked
   signal of an exiting thread is lost with it.                            *)
EXTENDS Integers, FiniteSets

CONSTANTS Ms,        \* threads that run goroutines
          Ks,        \* threads that request preemption (GC, sysmon, STW)
          None,
          Variant    \* "current", "no_adjustment" or "with_swap"

VARIABLES
  mpc,       \* "running", "handling", "exit1", "exit2", "exit3", "dead"
  scan,      \* _Gscan bit of each thread's goroutine
  blocked,   \* signals blocked (sigblock)
  signal,    \* signal in the kernel, on its way to the thread
  pending,   \* m.signalPending
  count,     \* pendingPreemptSignals
  kpc, km,   \* the preempting side, and the M it saved
  readers,   \* execLock: threads holding rlock
  epc        \* syscall.Exec: "no", "wants", "waiting", "exec"
vars == <<mpc, scan, blocked, signal, pending, count, kpc, km, readers, epc>>

Init == /\ mpc = [m \in Ms |-> "running"] /\ scan = [m \in Ms |-> FALSE]
        /\ blocked = [m \in Ms |-> FALSE] /\ signal = [m \in Ms |-> FALSE]
        /\ pending = [m \in Ms |-> FALSE] /\ count = 0
        /\ kpc = [k \in Ks |-> "k0"] /\ km = [k \in Ks |-> None]
        /\ readers = {} /\ epc = "no"

KGoto(k, l) == kpc' = [kpc EXCEPT ![k] = l]
MGoto(m, l) == mpc' = [mpc EXCEPT ![m] = l]
mm == <<mpc, blocked>>
kk == <<kpc, km, readers>>

\* ---- preemptone / suspendG call preemptM(gp) holding the _Gscan bit ----
K0(k) == /\ kpc[k] = "k0" /\ \E m \in Ms :
             /\ mpc[m] = "running" /\ ~scan[m]
             /\ scan' = [scan EXCEPT ![m] = TRUE] /\ km' = [km EXCEPT ![k] = m]
         /\ KGoto(k, "k1") /\ UNCHANGED <<mm, signal, pending, count, readers, epc>>
\* mp := gp.m; releases _Gscan. From here on mp may be stale.
K1(k) == /\ kpc[k] = "k1" /\ scan' = [scan EXCEPT ![km[k]] = FALSE] /\ KGoto(k, "k2")
         /\ UNCHANGED <<mm, signal, pending, count, km, readers, epc>>
\* execLock.rlock: waits if there is a writer
K2(k) == /\ kpc[k] = "k2" /\ epc \in {"no"} /\ readers' = readers \cup {k} /\ KGoto(k, "k3")
         /\ UNCHANGED <<mm, scan, signal, pending, count, km, epc>>
\* signalPending.CompareAndSwap(0, 1)
K3(k) == /\ kpc[k] = "k3"
         /\ IF pending[km[k]] THEN KGoto(k, "k6") /\ UNCHANGED pending
            ELSE pending' = [pending EXCEPT ![km[k]] = TRUE] /\ KGoto(k, "k4")
         /\ UNCHANGED <<mm, scan, signal, count, km, readers, epc>>
K4(k) == /\ kpc[k] = "k4" /\ count' = count + 1 /\ KGoto(k, "k5")
         /\ UNCHANGED <<mm, scan, signal, pending, km, readers, epc>>
\* signalM: pthread_kill
K5(k) == /\ kpc[k] = "k5" /\ KGoto(k, "k6")
         /\ signal' = [signal EXCEPT ![km[k]] = (mpc[km[k]] /= "dead")]
         /\ UNCHANGED <<mm, scan, pending, count, km, readers, epc>>
K6(k) == /\ kpc[k] = "k6" /\ readers' = readers \ {k} /\ KGoto(k, "k0")
         /\ km' = [km EXCEPT ![k] = None]
         /\ UNCHANGED <<mm, scan, signal, pending, count, epc>>

\* ---- target thread ----
\* doSigPreempt: signalPending.Store(0), then the count
Handle1(m) == /\ mpc[m] = "running" /\ signal[m] /\ ~blocked[m] /\ MGoto(m, "handling")
              /\ signal' = [signal EXCEPT ![m] = FALSE] /\ pending' = [pending EXCEPT ![m] = FALSE]
              /\ UNCHANGED <<blocked, scan, count, kk, epc>>
Handle2(m) == /\ mpc[m] = "handling" /\ count' = count - 1 /\ MGoto(m, "running")
              /\ UNCHANGED <<blocked, scan, signal, pending, kk, epc>>
\* The goroutine locked to the thread (LockOSThread) ends: goexit0 -> mexit.
\* casgstatus(_Grunning, _Gdead) waits for the _Gscan bit.
Exit0(m) == /\ mpc[m] = "running" /\ ~scan[m] /\ MGoto(m, "exit1")
            /\ UNCHANGED <<blocked, scan, signal, pending, count, kk, epc>>
Exit1(m) == /\ mpc[m] = "exit1" /\ blocked' = [blocked EXCEPT ![m] = TRUE] /\ MGoto(m, "exit2")
            /\ UNCHANGED <<scan, signal, pending, count, kk, epc>>
\* Before sigblock the signal is still handled, with no goroutine anymore
HandleExiting(m) == /\ mpc[m] = "exit1" /\ signal[m]
                    /\ signal' = [signal EXCEPT ![m] = FALSE] /\ count' = count - 1
                    /\ pending' = [pending EXCEPT ![m] = FALSE]
                    /\ UNCHANGED <<mm, scan, kk, epc>>
\* "if mp.signalPending.Load() != 0 { pendingPreemptSignals.Add(-1) }"
Exit2(m) == /\ mpc[m] = "exit2" /\ MGoto(m, "exit3")
            /\ count' = IF pending[m] /\ Variant /= "no_adjustment" THEN count - 1 ELSE count
            /\ pending' = IF Variant = "with_swap" THEN [pending EXCEPT ![m] = TRUE] ELSE pending
            /\ UNCHANGED <<blocked, scan, signal, kk, epc>>
Exit3(m) == /\ mpc[m] = "exit3" /\ MGoto(m, "dead") /\ signal' = [signal EXCEPT ![m] = FALSE]
            /\ UNCHANGED <<blocked, scan, pending, count, kk, epc>>

\* ---- syscall.Exec ----
E0 == /\ epc = "no" /\ epc' = "wants"
      /\ UNCHANGED <<mm, scan, signal, pending, count, kk>>
E1 == /\ epc = "wants" /\ readers = {} /\ epc' = "waiting"
      /\ UNCHANGED <<mm, scan, signal, pending, count, kk>>
E2 == /\ epc = "waiting" /\ count <= 0 /\ epc' = "exec"
      /\ UNCHANGED <<mm, scan, signal, pending, count, kk>>
\* execve failed: AfterExec releases the lock
E3 == /\ epc = "exec" /\ epc' = "no"
      /\ UNCHANGED <<mm, scan, signal, pending, count, kk>>

KStep(k) == K1(k) \/ K2(k) \/ K3(k) \/ K4(k) \/ K5(k) \/ K6(k)
MStep(m) == Handle1(m) \/ Handle2(m) \/ Exit1(m) \/ HandleExiting(m) \/ Exit2(m) \/ Exit3(m)
Next == \/ \E k \in Ks : K0(k) \/ KStep(k)
        \/ \E m \in Ms : Exit0(m) \/ MStep(m)
        \/ E0 \/ E1 \/ E2 \/ E3
Spec == /\ Init /\ [][Next]_vars /\ WF_vars(E1) /\ WF_vars(E2)
        /\ \A k \in Ks : WF_vars(KStep(k))
        /\ \A m \in Ms : WF_vars(MStep(m))

\* syscall.Exec, once called, reaches execve
ExecFinishes == (epc = "wants") ~> (epc = "exec")
\* Why the count exists: no deliverable signal during execve. (The blocked
\* signal of an exiting thread dies with it.)
NoSignalDuringExec == epc = "exec" => \A m \in Ms : ~(signal[m] /\ ~blocked[m])
=============================================================================
