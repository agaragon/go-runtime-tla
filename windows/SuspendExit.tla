----------------------------- MODULE SuspendExit -----------------------------
(* Windows: preemption with SuspendThread, the CPU profiler and ExitProcess.

   Code described: golang/go @ 371ba8d4, src/runtime
     os_windows.go  exit 558, profileLoop 1175, preemptM 1300
     proc.go        reentersyscall 4835 (the status change waits for _Gscan)
   Operating system: SuspendThread only records the request; GetThreadContext
   is what waits for the suspension to take effect. ExitProcess kills the other
   threads, and a suspension already requested can still stop the exiting
   thread: the process then hangs. That is what the comment in exit() says. *)
EXTENDS Naturals, FiniteSets

CONSTANTS Ts,            \* threads that run Go and external code
          None,
          WithProfiler,  \* CPU profiler on
          GoExit,        \* the program may call os.Exit
          ExternalExit,  \* external (C) code may call ExitProcess
          Variant        \* "current", "preempt_no_gscan", "profiler_with_lock"

Prof == "profiler"
Pre  == "preemptor"
Suspenders == {Prof, Pre}

VARIABLES
  tpc,       \* "go", "external", "exitLock", "exitProc", "done"
  scan,      \* the goroutine's _Gscan bit
  requested,  \* suspensions requested and not yet undone (kernel counter)
  suspended,  \* the suspension is in effect
  qpc, qt,   \* the suspending side: program point and target
  lock,      \* suspendLock
  alive      \* does the suspending side still exist?
vars == <<tpc, scan, requested, suspended, qpc, qt, lock, alive>>

Init == /\ tpc = [t \in Ts |-> "go"] /\ scan = [t \in Ts |-> FALSE]
        /\ requested = [t \in Ts |-> {}] /\ suspended = [t \in Ts |-> FALSE]
        /\ qpc = [q \in Suspenders |-> "q0"] /\ qt = [q \in Suspenders |-> None]
        /\ lock = None /\ alive = TRUE

TGoto(t, l) == tpc' = [tpc EXCEPT ![t] = l]
QGoto(q, l) == qpc' = [qpc EXCEPT ![q] = l]
Exiting == \E t \in Ts : tpc[t] \in {"exitProc", "done"}

\* ---- threads ----
CanRun(t) == ~suspended[t] /\ (alive \/ tpc[t] = "exitProc")
EnterC(t) == /\ CanRun(t) /\ tpc[t] = "go" /\ ~scan[t] /\ TGoto(t, "external")
             /\ UNCHANGED <<scan, requested, suspended, qpc, qt, lock, alive>>
ReturnC(t) == /\ CanRun(t) /\ tpc[t] = "external" /\ TGoto(t, "go")
              /\ UNCHANGED <<scan, requested, suspended, qpc, qt, lock, alive>>
\* os.Exit: exit() takes suspendLock and only then calls ExitProcess
ExitGo1(t) == /\ GoExit /\ CanRun(t) /\ tpc[t] = "go" /\ TGoto(t, "exitLock")
              /\ UNCHANGED <<scan, requested, suspended, qpc, qt, lock, alive>>
ExitGo2(t) == /\ CanRun(t) /\ tpc[t] = "exitLock" /\ lock = None /\ lock' = t
              /\ TGoto(t, "exitProc") /\ alive' = FALSE
              /\ UNCHANGED <<scan, requested, suspended, qpc, qt>>
\* external code calls ExitProcess knowing nothing about suspendLock
ExitC(t) == /\ ExternalExit /\ CanRun(t) /\ tpc[t] = "external"
            /\ TGoto(t, "exitProc") /\ alive' = FALSE
            /\ UNCHANGED <<scan, requested, suspended, qpc, qt, lock>>
Finish(t) == /\ CanRun(t) /\ tpc[t] = "exitProc" /\ TGoto(t, "done")
             /\ UNCHANGED <<scan, requested, suspended, qpc, qt, lock, alive>>
\* The kernel makes a suspension request take effect, at some point
Kernel(t) == /\ requested[t] /= {} /\ ~suspended[t] /\ tpc[t] /= "done"
             /\ suspended' = [suspended EXCEPT ![t] = TRUE]
             /\ UNCHANGED <<tpc, scan, requested, qpc, qt, lock, alive>>

\* ---- the suspending side ----
UsesLock(q) == q = Pre \/ Variant = "profiler_with_lock"
\* preemptM requires the goroutine in _Grunning and holds _Gscan; the profiler
\* suspends any thread, even one in external code
Q0(q) == /\ alive /\ qpc[q] = "q0" /\ (q = Prof => WithProfiler)
         /\ \E t \in Ts :
              /\ q = Pre => tpc[t] \in {"go", "exitLock"} /\ ~scan[t]
              /\ scan' = IF q = Pre /\ Variant /= "preempt_no_gscan"
                           THEN [scan EXCEPT ![t] = TRUE] ELSE scan
              /\ qt' = [qt EXCEPT ![q] = t]
         /\ QGoto(q, "q1") /\ UNCHANGED <<tpc, requested, suspended, lock, alive>>
Q1(q) == /\ alive /\ qpc[q] = "q1" /\ QGoto(q, "q2")
         /\ IF UsesLock(q) THEN lock = None /\ lock' = q ELSE UNCHANGED lock
         /\ UNCHANGED <<tpc, scan, requested, suspended, qt, alive>>
Q2(q) == /\ alive /\ qpc[q] = "q2" /\ QGoto(q, "q3")                \* SuspendThread
         /\ requested' = [requested EXCEPT ![qt[q]] = @ \cup {q}]
         /\ UNCHANGED <<tpc, scan, suspended, qt, lock, alive>>
Q3(q) == /\ alive /\ qpc[q] = "q3" /\ suspended[qt[q]] /\ QGoto(q, "q4")  \* GetThreadContext
         /\ lock' = IF UsesLock(q) THEN None ELSE lock
         /\ UNCHANGED <<tpc, scan, requested, suspended, qt, alive>>
Q4(q) == /\ alive /\ qpc[q] = "q4" /\ QGoto(q, "q5")                \* ResumeThread
         /\ requested' = [requested EXCEPT ![qt[q]] = @ \ {q}]
         /\ suspended' = [suspended EXCEPT ![qt[q]] = (requested[qt[q]] /= {q})]
         /\ UNCHANGED <<tpc, scan, qt, lock, alive>>
Q5(q) == /\ alive /\ qpc[q] = "q5" /\ QGoto(q, "q0")
         /\ scan' = IF q = Pre THEN [scan EXCEPT ![qt[q]] = FALSE] ELSE scan
         /\ qt' = [qt EXCEPT ![q] = None]
         /\ UNCHANGED <<tpc, requested, suspended, lock, alive>>

QStep(q) == Q1(q) \/ Q2(q) \/ Q3(q) \/ Q4(q) \/ Q5(q)
Next == \/ \E t \in Ts : \/ EnterC(t) \/ ReturnC(t) \/ ExitGo1(t) \/ ExitGo2(t)
                         \/ ExitC(t) \/ Finish(t) \/ Kernel(t)
        \/ \E q \in Suspenders : Q0(q) \/ QStep(q)
Spec == /\ Init /\ [][Next]_vars
        /\ \A t \in Ts : SF_vars(ExitGo2(t)) /\ WF_vars(Finish(t)) /\ WF_vars(Kernel(t))
        /\ \A q \in Suspenders : SF_vars(Q1(q)) /\ WF_vars(Q2(q) \/ Q3(q) \/ Q4(q) \/ Q5(q))

\* A caller of ExitProcess is never suspended with nobody to resume it
ExitNeverHangs == \A t \in Ts : tpc[t] = "exitProc" => ~suspended[t]
\* Asking to exit leads to exiting
ProcessFinishes == \A t \in Ts : (tpc[t] = "exitLock") ~> Exiting
=============================================================================
