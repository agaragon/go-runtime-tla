------------------------------ MODULE SuspendG -------------------------------
(* The Go GC: suspendG, used to pause a goroutine and scan its stack.

   Code described: golang/go @ 371ba8d4, src/runtime
     preempt.go      suspendG 106 (the _Grunning case: 206-288)
     signal_unix.go  doSigPreempt 342, preemptM 373

   The target runs a loop with no function calls: only the asynchronous
   preemption signal stops it, and only if it arrives at a safe point.
   Time becomes a boolean: the nextPreemptM deadline has passed or not.    *)
EXTENDS Naturals

CONSTANTS Ms, None,
          MaxGen,       \* preemptGen is counted modulo MaxGen
          MaxMoves,     \* how many times the target may leave its thread on its own
          Variant       \* "current" or "before_d4fc38b"

VARIABLES
  gstatus,              \* "running", "runnable", "preempted"
  gm, gscan,            \* g.m and the _Gscan bit
  request,              \* g.preemptStop /\ g.preempt /\ stackguard0 = stackPreempt
  gen, pending,         \* m.preemptGen, m.signalPending
  pc, asyncM, asyncGen, deadline,  \* locals of suspendG
  signalM,              \* the M that preemptM saved before releasing _Gscan
  stopped, moves
vars == <<gstatus, gm, gscan, request, gen, pending, pc, asyncM, asyncGen, deadline, signalM, stopped, moves>>
target == <<gstatus, gm, gscan, request, moves>>
signals == <<gen, pending>>
sg == <<pc, asyncM, asyncGen, deadline, signalM, stopped>>

Init == /\ gstatus = "running" /\ gm \in Ms /\ gscan = FALSE /\ request = FALSE
        /\ gen = [m \in Ms |-> 0] /\ pending = [m \in Ms |-> FALSE]
        /\ pc = "look" /\ asyncM = None /\ asyncGen = 0 /\ deadline = "zero"
        /\ signalM = None /\ stopped = FALSE /\ moves = 0

\* ---- suspendG ----
StillPending == asyncM /= None /\ asyncM = gm /\ gen[asyncM] = asyncGen
Look ==
  /\ pc = "look" /\ ~gscan
  /\ IF gstatus = "running"
       THEN /\ IF request /\ (StillPending \/ (Variant = "current" /\ deadline = "waiting"))
                 THEN UNCHANGED <<pc, gscan>>                    \* break: try again
                 ELSE gscan' = TRUE /\ pc' = "request"           \* castogscanstatus
            /\ UNCHANGED stopped
       ELSE gscan' = TRUE /\ pc' = "done" /\ stopped' = TRUE     \* already stopped
  /\ UNCHANGED <<gstatus, gm, request, moves, signals, asyncM, asyncGen, deadline, signalM>>
Request ==
  /\ pc = "request" /\ request' = TRUE
  /\ LET needed == asyncM /= gm \/ asyncGen /= gen[gm] IN
     IF ~needed
       THEN pc' = "look" /\ gscan' = FALSE /\ UNCHANGED <<asyncM, asyncGen, signalM>>
       ELSE \/ /\ deadline /= "waiting"                \* now >= nextPreemptM
               /\ asyncM' = gm /\ asyncGen' = gen[gm]
               /\ signalM' = gm /\ gscan' = FALSE /\ pc' = "signal"
            \/ /\ deadline = "waiting"                 \* too early: does not send
               /\ asyncM' = IF Variant = "current" THEN None ELSE gm
               /\ asyncGen' = gen[gm]
               /\ gscan' = FALSE /\ pc' = "look" /\ UNCHANGED signalM
  /\ UNCHANGED <<gstatus, gm, moves, signals, deadline, stopped>>
\* preemptM: signalPending.CompareAndSwap(0, 1); then the new deadline
Signal == /\ pc = "signal" /\ pending' = [pending EXCEPT ![signalM] = TRUE]
          /\ signalM' = None /\ deadline' = "waiting" /\ pc' = "look"
          /\ UNCHANGED <<target, gen, asyncM, asyncGen, stopped>>
Expire == /\ deadline = "waiting" /\ deadline' = "zero"
          /\ UNCHANGED <<target, signals, pc, asyncM, asyncGen, signalM, stopped>>

\* ---- target ----
\* doSigPreempt on thread m: stops the target only at a safe point; always acks
Handle(m, safe) ==
  /\ pending[m] /\ (safe => gstatus = "running" /\ gm = m /\ request /\ ~gscan)
  /\ gstatus' = IF safe THEN "preempted" ELSE gstatus
  /\ gen' = [gen EXCEPT ![m] = (@ + 1) % MaxGen] /\ pending' = [pending EXCEPT ![m] = FALSE]
  /\ UNCHANGED <<gm, gscan, request, moves, sg>>
\* The scheduler may take the target off its thread and resume it on another
\* (execute clears g.preempt and stackguard0)
Leave == /\ gstatus = "running" /\ ~gscan /\ gstatus' = "runnable"
         /\ moves < MaxMoves /\ moves' = moves + 1
         /\ UNCHANGED <<gm, gscan, request, signals, sg>>
Return(m) == /\ gstatus = "runnable" /\ ~gscan /\ gstatus' = "running" /\ gm' = m
             /\ request' = FALSE /\ UNCHANGED <<gscan, moves, signals, sg>>

Next == \/ Look \/ Request \/ Signal \/ Expire \/ Leave
        \/ \E m \in Ms : Handle(m, TRUE) \/ Handle(m, FALSE) \/ Return(m)

(* Fairness: suspendG spins, the deadline passes, a signal that was sent
   arrives and, if infinitely many arrive, some land on a safe point. Nothing
   forces the target to leave its thread on its own. MaxMoves is needed:
   without it TLC shows a target that switches threads forever, always in the
   window between request and signal, a race the code accepts ("best effort"). *)
Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Look \/ Request \/ Signal) /\ WF_vars(Expire)
        /\ \A m \in Ms : /\ WF_vars(Handle(m, TRUE) \/ Handle(m, FALSE))
                         /\ SF_vars(Handle(m, TRUE)) /\ WF_vars(Return(m))

\* suspendG only returns the goroutine stopped and with the _Gscan bit held
OnlyWhenOwned == stopped => gscan /\ gstatus /= "running"
AlwaysSuspends == <>stopped
=============================================================================
