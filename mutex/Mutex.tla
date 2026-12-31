-------------------------------- MODULE Mutex --------------------------------
(* runtime.mutex, the internal lock that all threads contend for, and the
   operating system semaphore they sleep on.

   Code described: golang/go @ 371ba8d4, src/runtime
     lock_spinbit.go  lock2 153-270, unlock2 280-345, unlock2Wake 360-475
     lock_futex.go    semasleep/semawakeup (Linux, FreeBSD)
     os_darwin.go     semasleep/semawakeup 41-89 (pthread mutex + cond)
     os_windows.go    semasleep/semawakeup 671-762 (auto-reset event)
   Difference between systems: Linux and macOS count wakeups; the Windows event
   stores at most one, and a second wakeup is lost.                          *)
EXTENDS Naturals, FiniteSets

CONSTANTS Ms, None, Rounds,
  OS,              \* "counter" (Linux, macOS) or "event" (Windows)
  LowLatency,      \* mutexPreferLowLatency: TRUE only for sched.lock
  Variant          \* "current", "no_hint", "no_retire"

VARIABLES
  k,       \* the lock word: [l, s, spin, sl, head]
  next,    \* m.mWaitList.next
  sem,     \* each thread's semaphore
  pc, v,   \* v: last read (or swap) of the word
  spinning, atTail, \* weSpin, atTail
  committed,  \* committed in unlock2Wake
  antiStarve,  \* antiStarve
  left     \* how many more times it will lock
vars == <<k, next, sem, pc, v, spinning, atTail, committed, antiStarve, left>>

Zero == [l |-> FALSE, s |-> FALSE, spin |-> FALSE, sl |-> FALSE, head |-> None]
Init == /\ k = Zero /\ next = [m \in Ms |-> None] /\ sem = [m \in Ms |-> 0]
        /\ pc = [m \in Ms |-> "outside"] /\ v = [m \in Ms |-> Zero]
        /\ spinning = [m \in Ms |-> FALSE] /\ atTail = [m \in Ms |-> FALSE]
        /\ committed = [m \in Ms |-> None] /\ antiStarve = [m \in Ms |-> FALSE]
        /\ left = [m \in Ms |-> Rounds]

Goto(m, p) == pc' = [pc EXCEPT ![m] = p]
Load(m) == v' = [v EXCEPT ![m] = k]

\* ---------------- lock2 ----------------
L1(m) == /\ pc[m] = "outside" /\ left[m] > 0                    \* Xchg8(locked)
         /\ left' = [left EXCEPT ![m] = @ - 1]
         /\ k' = [k EXCEPT !.l = TRUE, !.s = FALSE]
         /\ Load(m)
         /\ Goto(m, IF k.l THEN "load" ELSE IF k.s THEN "or8" ELSE "inside")
         /\ spinning' = [spinning EXCEPT ![m] = FALSE] /\ atTail' = [atTail EXCEPT ![m] = FALSE]
         /\ UNCHANGED <<next, sem, committed, antiStarve>>
Or8(m) == /\ pc[m] = "or8" /\ Goto(m, "inside")
          /\ k' = [k EXCEPT !.s = TRUE]
          /\ UNCHANGED <<next, sem, v, spinning, atTail, committed, antiStarve, left>>
LLoad(m) == /\ pc[m] = "load" /\ Load(m) /\ Goto(m, "try")
            /\ UNCHANGED <<k, next, sem, spinning, atTail, committed, antiStarve, left>>
\* v says the lock is free: try to take it
Acquire(m) ==
  /\ pc[m] = "try" /\ ~v[m].l
  /\ IF spinning[m]
       THEN IF k = v[m]
              THEN k' = [k EXCEPT !.spin = FALSE, !.l = TRUE,
                         !.s = (k.sl \/ k.head # None)] /\ Goto(m, "inside")
              ELSE UNCHANGED k /\ Goto(m, "load")
       ELSE /\ k' = [k EXCEPT !.l = TRUE, !.s = Variant # "no_hint"]    \* Xchg8
            /\ Goto(m, IF k.l THEN "load" ELSE "inside")
  /\ UNCHANGED <<next, sem, v, spinning, atTail, committed, antiStarve, left>>
\* v says it is taken: try to become the spinning thread
Spin(m) ==
  /\ pc[m] = "try" /\ v[m].l
  /\ IF ~spinning[m] /\ ~v[m].spin /\ k = v[m]
       THEN /\ k' = [k EXCEPT !.spin = TRUE]
            /\ v' = [v EXCEPT ![m].spin = TRUE]
            /\ spinning' = [spinning EXCEPT ![m] = TRUE]
       ELSE UNCHANGED <<k, v, spinning>>
  /\ Goto(m, "decide")
  /\ UNCHANGED <<next, sem, atTail, committed, antiStarve, left>>
Reload(m) == /\ pc[m] = "decide" /\ (spinning[m] \/ atTail[m] \/ LowLatency)
             /\ Goto(m, "load")
             /\ UNCHANGED <<k, next, sem, v, spinning, atTail, committed, antiStarve, left>>
GoSleep(m) == /\ pc[m] = "decide" /\ Goto(m, "push")
              /\ next' = [next EXCEPT ![m] = v[m].head]
              /\ UNCHANGED <<k, sem, v, spinning, atTail, committed, antiStarve, left>>
Push(m) ==
  /\ pc[m] = "push"
  /\ IF k = v[m]
       THEN /\ k' = [k EXCEPT !.head = m, !.s = TRUE,
                     !.spin = IF spinning[m] /\ Variant # "no_retire" THEN FALSE ELSE @]
            /\ spinning' = [spinning EXCEPT ![m] = FALSE]
            /\ Goto(m, "asleep") /\ UNCHANGED next
       ELSE /\ next' = [next EXCEPT ![m] = None]
            /\ Goto(m, "load") /\ UNCHANGED <<k, spinning>>
  /\ UNCHANGED <<sem, v, atTail, committed, antiStarve, left>>
Wake(m) == /\ pc[m] = "asleep" /\ sem[m] > 0                    \* semasleep(-1)
           /\ sem' = [sem EXCEPT ![m] = @ - 1]
           /\ atTail' = [atTail EXCEPT ![m] = (next[m] = None)]
           /\ next' = [next EXCEPT ![m] = None]
           /\ Goto(m, "load")
           /\ UNCHANGED <<k, v, spinning, committed, antiStarve, left>>

\* ---------------- unlock2 ----------------
U1(m) == /\ pc[m] = "inside"                                    \* Xchg8(0)
         /\ k' = [k EXCEPT !.l = FALSE, !.s = FALSE]
         /\ Goto(m, IF k.s THEN "w1" ELSE "outside")
         /\ UNCHANGED <<next, sem, v, spinning, atTail, committed, antiStarve, left>>
\* with contention sampling: releases the lock and takes the stack in one CAS
U1Sampled(m) ==
  /\ pc[m] = "inside" /\ k.head # None /\ ~k.sl
  /\ k' = [k EXCEPT !.l = FALSE, !.s = FALSE, !.sl = TRUE]
  /\ Goto(m, "w1stack")
  /\ UNCHANGED <<next, sem, v, spinning, atTail, committed, antiStarve, left>>
\* ---------------- unlock2Wake ----------------
W1(m) == /\ pc[m] = "w1"
         /\ Load(m) /\ committed' = [committed EXCEPT ![m] = None]
         /\ \E anti \in BOOLEAN :
              /\ antiStarve' = [antiStarve EXCEPT ![m] = anti]
              /\ Goto(m, IF anti \/ ~k.spin \/ LowLatency THEN "w2" ELSE "outside")
         /\ UNCHANGED <<k, next, sem, spinning, atTail, left>>
W1Stack(m) == /\ pc[m] = "w1stack" /\ Load(m) /\ committed' = [committed EXCEPT ![m] = None]
              /\ \E anti \in BOOLEAN : antiStarve' = [antiStarve EXCEPT ![m] = anti]
              /\ Goto(m, "w3")
              /\ UNCHANGED <<k, next, sem, spinning, atTail, left>>
W2(m) == /\ pc[m] = "w2"
         /\ IF v[m].head = None \/ v[m].sl
              THEN Goto(m, "outside") /\ UNCHANGED <<k, v>>
              ELSE IF k = v[m]
                THEN k' = [k EXCEPT !.sl = TRUE] /\ Goto(m, "w3") /\ UNCHANGED v
                ELSE Load(m) /\ UNCHANGED <<k, pc>>
         /\ UNCHANGED <<next, sem, spinning, atTail, committed, antiStarve, left>>
RECURSIVE Last(_)
Last(m) == IF next[m] = None THEN m ELSE Last(next[m])
RECURSIVE Before(_, _)
Before(p, x) == IF next[p] = x THEN p ELSE Before(next[p], x)
\* picks whom to wake, pops it from the stack and releases the stack (CAS)
W3(m) ==
  /\ pc[m] = "w3"
  /\ LET mp == v[m].head
         u  == Last(mp)
         newCommitted == IF committed[m] # None THEN committed[m]
                         ELSE IF antiStarve[m] /\ u # mp THEN u ELSE None
         target == IF committed[m] # None THEN committed[m]
                   ELSE IF antiStarve[m] THEN u
                   ELSE IF ~v[m].spin \/ LowLatency THEN mp ELSE None
     IN /\ next' = IF committed[m] = None /\ newCommitted # None
                     THEN [next EXCEPT ![Before(mp, u)] = next[u]] ELSE next
        /\ IF k = v[m]
             THEN /\ k' = [k EXCEPT !.sl = FALSE,
                            !.head = IF target = mp THEN next[mp] ELSE @]
                  /\ committed' = [committed EXCEPT ![m] = target]
                  /\ Goto(m, IF target = None THEN "outside" ELSE "w4")
                  /\ UNCHANGED v
             ELSE Load(m) /\ committed' = [committed EXCEPT ![m] = newCommitted] /\ UNCHANGED <<k, pc>>
  /\ UNCHANGED <<sem, spinning, atTail, antiStarve, left>>
W4(m) == /\ pc[m] = "w4"                                        \* semawakeup
         /\ sem' = [sem EXCEPT ![committed[m]] = IF OS = "event" THEN 1 ELSE @ + 1]
         /\ committed' = [committed EXCEPT ![m] = None] /\ Goto(m, "outside")
         /\ UNCHANGED <<k, next, v, spinning, atTail, antiStarve, left>>

AllDone == (\A m \in Ms : pc[m] = "outside" /\ left[m] = 0) /\ UNCHANGED vars
Next == AllDone \/ \E m \in Ms :
  L1(m) \/ Or8(m) \/ LLoad(m) \/ Acquire(m) \/ Spin(m) \/ Reload(m) \/ GoSleep(m)
  \/ Push(m) \/ Wake(m) \/ U1(m) \/ U1Sampled(m) \/ W1(m) \/ W1Stack(m)
  \/ W2(m) \/ W3(m) \/ W4(m)
Spec == Init /\ [][Next]_vars

\* TLC also reports "deadlock": someone asleep and nobody to wake them.
Exclusion == Cardinality({m \in Ms : pc[m] \in {"inside", "or8"}}) <= 1
OwnerHoldsLock == (\E m \in Ms : pc[m] \in {"inside", "or8"}) => k.l
OneStackOwner == Cardinality({m \in Ms : pc[m] = "w3"} \cup {m \in Ms : pc[m] = "w1stack"}) <= 1
\* If this holds, counter and event are equivalent: no wakeup is lost
OneWakeup == \A m \in Ms : sem[m] <= 1
               /\ Cardinality({x \in Ms : pc[x] = "w4" /\ committed[x] = m}) + sem[m] <= 1
WakeupOnlyForSleepers == \A m \in Ms : sem[m] > 0 => pc[m] = "asleep"
=============================================================================
