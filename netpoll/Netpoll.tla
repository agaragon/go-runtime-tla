------------------------------- MODULE Netpoll -------------------------------
(* A thread sleeps in the kernel waiting for network until the next timer.
   Another creates a shorter timer and must wake it, or put a new thread in
   charge of it.

   Code described: golang/go @ 371ba8d4, src/runtime
     proc.go           findRunnable 3529-3910, wakep 3316, wakeNetPoller 4118
     netpoll_epoll.go  netpollBreak 81, netpoll 113
     netpoll_kqueue.go, netpoll_kqueue_event.go
     netpoll_windows.go netpollBreak 130, netpoll 151
   Operating system:
     epoll   the eventfd stays ready until someone reads the counter
     kqueue  EV_CLEAR: whoever receives the event clears it, and must pass it on
     iocp    a queue: whoever receives the packet removes it, and must pass it on *)
EXTENDS Naturals, FiniteSets

CONSTANTS Ms, Ps, None, OS, m1, m2, p1,
  Network,    \* there are goroutines waiting for network
  Variant     \* "current", "no_rewake", "no_recheck",
              \* "no_needspinning", "delayed_write"

VARIABLES
  owner,      \* owner[p]: the thread holding the P, or None (idle P)
  pc, pu,     \* pu: local pollUntil. 0 none, 1 short timer, 2 long timer
  spinning, nms,  \* m.spinning and sched.nmspinning
  needspin,   \* sched.needspinning
  lastpoll,   \* FALSE while a thread sleeps in netpoll (lastpoll == 0)
  pollU,      \* sched.pollUntil
  timer,      \* each P's next timer
  buf,        \* timer write still in the store buffer
  sig, ev,    \* netpollWakeSig; event in the kernel (a count, for iocp)
  expired, created, ran, peek
vars == <<owner, pc, pu, spinning, nms, needspin, lastpoll, pollU, timer, buf, sig, ev, expired,
          created, ran, peek>>
sched == <<spinning, nms, needspin>>
pollVars == <<lastpoll, pollU, sig, ev>>
hist == <<expired, created, ran, peek>>

POf(m) == CHOOSE p \in Ps : owner[p] = m
IdlePs == {p \in Ps : owner[p] = None}
Min(S) == IF S \subseteq {0} THEN 0 ELSE CHOOSE x \in S \ {0} : \A y \in S \ {0} : x <= y
Goto(m, x) == pc' = [pc EXCEPT ![m] = x]

Init ==
  \* Threads and Ps are interchangeable: it is enough to fix who starts with what
  /\ owner \in {[p \in Ps |-> IF p = p1 THEN m1 ELSE None],
               [p \in Ps |-> IF p = p1 THEN m1 ELSE m2]}
  /\ pc = [m \in Ms |-> IF \E p \in Ps : owner[p] = m THEN "running" ELSE "parked"]
  /\ pu = [m \in Ms |-> 0] /\ spinning = [m \in Ms |-> FALSE] /\ nms = 0 /\ needspin = FALSE
  /\ lastpoll = TRUE /\ pollU = 0 /\ timer \in [Ps -> {0, 2}] /\ buf = None
  /\ sig = FALSE /\ ev = 0
  /\ expired = FALSE /\ created = FALSE /\ ran = FALSE /\ peek = "e0"

\* ---- a goroutine creates the short timer: maybeAdd + wakeNetPoller ----
Create(m) == /\ pc[m] = "running" /\ ~created /\ created' = TRUE /\ Goto(m, "n0")
             /\ IF Variant = "delayed_write"
                  THEN buf' = POf(m) /\ UNCHANGED timer
                  ELSE timer' = [timer EXCEPT ![POf(m)] = 1] /\ UNCHANGED buf
             /\ UNCHANGED <<owner, pu, sched, pollVars, expired, ran, peek>>
Drain == /\ buf # None /\ timer' = [timer EXCEPT ![buf] = 1] /\ buf' = None
         /\ UNCHANGED <<owner, pc, pu, sched, pollVars, hist>>
N0(m) == /\ pc[m] = "n0" /\ Goto(m, IF lastpoll THEN "k1" ELSE "n1")
         /\ UNCHANGED <<owner, pu, sched, pollVars, timer, buf, hist>>
N1(m) == /\ pc[m] = "n1" /\ Goto(m, IF pollU \in {0, 2} THEN "b1" ELSE "running")
         /\ UNCHANGED <<owner, pu, sched, pollVars, timer, buf, hist>>
\* netpollBreak
HasP(m) == \E p \in Ps : owner[p] = m
B1(m) == /\ pc[m] = "b1" /\ sig' = TRUE
         /\ Goto(m, IF ~sig THEN "b2" ELSE IF HasP(m) THEN "running" ELSE "parked")
         /\ UNCHANGED <<owner, pu, sched, lastpoll, pollU, ev, timer, buf, hist>>
B2(m) == /\ pc[m] = "b2" /\ ev' = IF OS = "iocp" THEN ev + 1 ELSE 1
         /\ Goto(m, IF HasP(m) THEN "running" ELSE "parked")
         /\ UNCHANGED <<owner, pu, sched, lastpoll, pollU, sig, timer, buf, hist>>
\* wakep
K1(m) == /\ pc[m] = "k1"
         /\ IF nms # 0 THEN Goto(m, "running") /\ UNCHANGED nms
                       ELSE Goto(m, "k2") /\ nms' = 1
         /\ UNCHANGED <<owner, pu, spinning, needspin, pollVars, timer, buf, hist>>
K2(m) == /\ pc[m] = "k2"
         /\ IF IdlePs = {}
              THEN /\ nms' = nms - 1 /\ Goto(m, "running") /\ UNCHANGED <<owner, spinning>>
                   /\ needspin' = (Variant # "no_needspinning")     \* pidlegetSpinning
              ELSE \E p \in IdlePs, x \in {y \in Ms : pc[y] = "parked"} :
                     /\ owner' = [owner EXCEPT ![p] = x]
                     /\ spinning' = [spinning EXCEPT ![x] = TRUE]
                     /\ pc' = [pc EXCEPT ![m] = "running", ![x] = "f0"]
                     /\ UNCHANGED <<nms, needspin>>
         /\ UNCHANGED <<pu, pollVars, timer, buf, hist>>

\* ---- findRunnable ----
Yield(m) == /\ pc[m] = "running" /\ Goto(m, "f0")
            /\ UNCHANGED <<owner, pu, sched, pollVars, timer, buf, hist>>
\* runs the expired timer; resetspinning calls wakep
RunTimer(m, p) ==
  /\ ran' = TRUE /\ timer' = [timer EXCEPT ![p] = 0]
  /\ IF spinning[m] THEN spinning' = [spinning EXCEPT ![m] = FALSE] /\ nms' = nms - 1 /\ Goto(m, "k1")
                         /\ UNCHANGED needspin
                    ELSE UNCHANGED sched /\ Goto(m, "running")
F0(m) == /\ pc[m] = "f0"
         /\ IF timer[POf(m)] = 1 /\ expired
              THEN RunTimer(m, POf(m)) /\ UNCHANGED pu
              ELSE /\ pu' = [pu EXCEPT ![m] = timer[POf(m)]] /\ Goto(m, "f2")
                   /\ UNCHANGED <<sched, timer, ran>>
         /\ UNCHANGED <<owner, pollVars, buf, expired, created, peek>>
F2(m) == /\ pc[m] = "f2"
         /\ IF spinning[m] \/ 2 * nms < Cardinality(Ps) - Cardinality(IdlePs)
              THEN IF spinning[m] THEN Goto(m, "f2r") /\ UNCHANGED sched
                   ELSE /\ spinning' = [spinning EXCEPT ![m] = TRUE] /\ nms' = nms + 1
                        /\ needspin' = FALSE /\ Goto(m, "f2r")
              ELSE Goto(m, "f3") /\ UNCHANGED sched
         /\ UNCHANGED <<owner, pu, pollVars, timer, buf, hist>>
F2R(m) == /\ pc[m] = "f2r"                                       \* stealWork
          /\ IF expired /\ \E p \in Ps : timer[p] = 1
               THEN /\ \E p \in Ps : timer[p] = 1 /\ RunTimer(m, p)
                    /\ UNCHANGED pu
               ELSE /\ pu' = [pu EXCEPT ![m] = Min({@} \cup {timer[p] : p \in Ps})]
                    /\ Goto(m, "f3") /\ UNCHANGED <<sched, timer, ran>>
          /\ UNCHANGED <<owner, pollVars, buf, expired, created, peek>>
F3(m) == /\ pc[m] = "f3"                                         \* under sched.lock
         /\ IF ~spinning[m] /\ needspin
              THEN /\ spinning' = [spinning EXCEPT ![m] = TRUE] /\ nms' = nms + 1
                   /\ needspin' = FALSE /\ Goto(m, "f0") /\ UNCHANGED owner
              ELSE /\ owner' = [owner EXCEPT ![POf(m)] = None]        \* pidleput
                   /\ Goto(m, IF spinning[m] THEN "f4" ELSE "f6") /\ UNCHANGED sched
         /\ UNCHANGED <<pu, pollVars, timer, buf, hist>>
F4(m) == /\ pc[m] = "f4" /\ nms' = nms - 1 /\ Goto(m, "f5")
         /\ UNCHANGED <<owner, pu, spinning, needspin, pollVars, timer, buf, hist>>  \* spinning = wasSpinning
F5(m) == /\ pc[m] = "f5" /\ Goto(m, "f6")                         \* checkTimersNoP
         /\ pu' = IF Variant = "no_recheck" THEN pu
                  ELSE [pu EXCEPT ![m] = Min({@} \cup {timer[p] : p \in Ps})]
         /\ UNCHANGED <<owner, sched, pollVars, timer, buf, hist>>
F6(m) == /\ pc[m] = "f6"
         /\ IF (Network \/ pu[m] # 0) /\ lastpoll
              THEN lastpoll' = FALSE /\ Goto(m, "f7") /\ UNCHANGED spinning
              ELSE /\ UNCHANGED lastpoll
                   /\ spinning' = [spinning EXCEPT ![m] = FALSE]
                   /\ Goto(m, IF pu[m] # 0 THEN "g1" ELSE "parked")
         /\ UNCHANGED <<owner, pu, nms, needspin, pollU, sig, ev, timer, buf, hist>>
G1(m) == /\ pc[m] = "g1"
         /\ Goto(m, IF pollU = 0 \/ pollU > pu[m] THEN "b1" ELSE "parked")
         /\ UNCHANGED <<owner, pu, sched, pollVars, timer, buf, hist>>
F7(m) == /\ pc[m] = "f7" /\ pollU' = pu[m] /\ Goto(m, "f8")
         /\ UNCHANGED <<owner, pu, sched, lastpoll, sig, ev, timer, buf, hist>>
\* inside the kernel: returns because of the event or the timeout
F8Ev(m) == /\ pc[m] = "f8" /\ ev > 0 /\ ev' = ev - 1 /\ Goto(m, "f9")
           /\ UNCHANGED <<owner, pu, sched, lastpoll, pollU, sig, timer, buf, hist>>
F8Timeout(m) == /\ pc[m] = "f8" /\ pu[m] = 1 /\ expired /\ Goto(m, "f10")
                /\ UNCHANGED <<owner, pu, sched, pollVars, timer, buf, hist>>
F9(m) == /\ pc[m] = "f9" /\ sig' = FALSE /\ Goto(m, "f10")
         /\ UNCHANGED <<owner, pu, sched, lastpoll, pollU, ev, timer, buf, hist>>
F10(m) == /\ pc[m] = "f10" /\ pollU' = 0 /\ Goto(m, "f11")
          /\ UNCHANGED <<owner, pu, sched, lastpoll, sig, ev, timer, buf, hist>>
F11(m) == /\ pc[m] = "f11" /\ lastpoll' = TRUE /\ Goto(m, "f12")
          /\ UNCHANGED <<owner, pu, sched, pollU, sig, ev, timer, buf, hist>>
F12(m) == /\ pc[m] = "f12"
          /\ IF IdlePs = {}
               THEN Goto(m, "parked") /\ spinning' = [spinning EXCEPT ![m] = FALSE]
                    /\ UNCHANGED <<owner, nms, needspin>>
               ELSE /\ \E p \in IdlePs : owner' = [owner EXCEPT ![p] = m]
                    /\ nms' = IF spinning[m] THEN nms + 1 ELSE nms
                    /\ needspin' = (needspin /\ ~spinning[m])
                    /\ Goto(m, "f0") /\ UNCHANGED spinning
          /\ UNCHANGED <<pu, pollVars, timer, buf, hist>>

\* ---- netpoll(0) from sysmon, findRunnable or pollWork, at any moment ----
\* With epoll it sees the eventfd and leaves it alone.
E0 == /\ peek = "e0" /\ OS # "epoll" /\ ev > 0 /\ ev' = ev - 1
      /\ peek' = IF Variant = "no_rewake" THEN "e0"
                 ELSE IF OS = "kqueue" THEN "e3" ELSE "e1"
      /\ UNCHANGED <<owner, pc, pu, sched, lastpoll, pollU, sig, timer, buf, expired, created, ran>>
E1 == /\ peek = "e1" /\ sig' = FALSE /\ peek' = "e2"
      /\ UNCHANGED <<owner, pc, pu, sched, lastpoll, pollU, ev, timer, buf, expired, created, ran>>
E2 == /\ peek = "e2" /\ sig' = TRUE /\ peek' = IF sig THEN "e0" ELSE "e3"
      /\ UNCHANGED <<owner, pc, pu, sched, lastpoll, pollU, ev, timer, buf, expired, created, ran>>
E3 == /\ peek = "e3" /\ peek' = "e0" /\ ev' = IF OS = "iocp" THEN ev + 1 ELSE 1
      /\ UNCHANGED <<owner, pc, pu, sched, lastpoll, pollU, sig, timer, buf, expired, created, ran>>

Time == /\ created /\ ~expired /\ expired' = TRUE
        /\ UNCHANGED <<owner, pc, pu, sched, pollVars, timer, buf, created, ran, peek>>

Step(m) == N0(m) \/ N1(m) \/ B1(m) \/ B2(m) \/ K1(m) \/ K2(m) \/ F0(m) \/ F2(m)
  \/ F2R(m) \/ F3(m) \/ F4(m) \/ F5(m) \/ F6(m) \/ G1(m) \/ F7(m) \/ F8Ev(m)
  \/ F8Timeout(m) \/ F9(m) \/ F10(m) \/ F11(m) \/ F12(m)
Next == Drain \/ Time \/ E0 \/ E1 \/ E2 \/ E3
        \/ \E m \in Ms : Create(m) \/ Yield(m) \/ Step(m)
\* We do not assume a running goroutine gives up its P (Yield has no fairness)
\* netpoll(0) is assumed to stop stealing the event at some point: SF on F8Ev
Spec == /\ Init /\ [][Next]_vars /\ WF_vars(Drain) /\ WF_vars(Time)
        /\ WF_vars(E1 \/ E2 \/ E3)
        /\ \A m \in Ms : WF_vars(Step(m)) /\ SF_vars(F8Ev(m))

OneInKernel == Cardinality({m \in Ms : pc[m] \in {"f7","f8","f9","f10","f11"}}) <= 1
SpinningBounded == nms <= Cardinality(Ms)
\* An expired timer cannot be stuck forever while some P is idle
TimerNotForgotten == []<>~(expired /\ ~ran /\ IdlePs # {})
=============================================================================
