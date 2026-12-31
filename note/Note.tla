-------------------------------- MODULE Note ---------------------------------
(* A thread sleeps on a runtime "note", with or without a timeout, and another
   wakes it. The note is reused every round, like sched.sysmonnote.

   Code described: golang/go @ 371ba8d4, src/runtime
     lock_futex.go   notewakeup, notetsleep_internal, semasleep, semawakeup
     lock_sema.go    notewakeup, notesleep, notetsleep_internal
     os_darwin.go    semasleep/semawakeup 41-89
     os_windows.go   semasleep/semawakeup 671-762
     proc.go         sysmon 6692-6710 and callers of notewakeup(&sched.sysmonnote)
   Assumptions about the system: the timeout can expire at any moment, together
   with the wakeup; futex and pthread_cond_wait can return for no reason; the
   Windows event stores at most one wakeup.                                  *)
EXTENDS Integers

CONSTANTS
  OS,        \* "futex", "pthread", "event", "futexsema", "futexsema_old"
  Rounds,
  Variant    \* "current", "no_consume" (timeout expires and the wakeup is left over)

VARIABLES
  key,       \* n.key: "0", "m" (registered) or "1" (locked)
  sem,       \* the thread's semaphore; negative only in futexsema
  asleepK,   \* the thread is inside the kernel, asleep
  d, a,      \* where the sleeper and the waker are
  timed,     \* this round has a timeout
  waiting,   \* sched.sysmonwait
  lock,      \* sched.lock: "free", "d", "a"
  woken,     \* there was a notewakeup in this round
  ret, round
vars == <<key, sem, asleepK, d, a, timed, waiting, lock, woken, ret, round>>

Init == /\ key = "0" /\ sem = 0 /\ asleepK = FALSE /\ d = "start" /\ a = "idle"
        /\ timed \in BOOLEAN /\ waiting = FALSE /\ lock = "free"
        /\ woken = FALSE /\ ret = "none" /\ round = 1

Debt == OS \in {"futexsema", "futexsema_old"}

\* ---- the sleeper ----
DStart == /\ d = "start" /\ round <= Rounds /\ lock = "free"
          /\ waiting' = TRUE /\ woken' = FALSE /\ ret' = "none"
          /\ timed' \in BOOLEAN
          /\ d' = IF OS = "futex" THEN "fread" ELSE "reg"
          /\ UNCHANGED <<key, sem, asleepK, a, lock, round>>
\* futex: looks at the key; the kernel only sleeps if it is still 0
FRead == /\ d = "fread" /\ d' = IF key # "0" THEN "return" ELSE "fsleep"
         /\ ret' = IF key # "0" THEN "yes" ELSE ret
         /\ UNCHANGED <<key, sem, asleepK, a, timed, waiting, lock, woken, round>>
FSleep == /\ d = "fsleep" /\ ~asleepK
          /\ IF key = "0" THEN asleepK' = TRUE /\ UNCHANGED d
             ELSE d' = "fread" /\ UNCHANGED asleepK
          /\ UNCHANGED <<key, sem, a, timed, waiting, lock, woken, ret, round>>
FTimeout == /\ d = "fsleep" /\ asleepK /\ timed /\ asleepK' = FALSE
            /\ d' = "ftimeout"
            /\ UNCHANGED <<key, sem, a, timed, waiting, lock, woken, ret, round>>
FEnd == /\ d = "ftimeout" /\ ret' = (IF key # "0" THEN "yes" ELSE "no")
        /\ d' = "return"
        /\ UNCHANGED <<key, sem, asleepK, a, timed, waiting, lock, woken, round>>
FSpurious == /\ d = "fsleep" /\ asleepK /\ asleepK' = FALSE /\ d' = "fread"  \* EINTR
             /\ UNCHANGED <<key, sem, a, timed, waiting, lock, woken, ret, round>>
\* semaphore: registers the thread in the key
Register == /\ d = "reg"
            /\ IF key = "0" THEN /\ key' = "m" /\ d' = "ask" /\ UNCHANGED ret
                            ELSE /\ d' = "return" /\ ret' = "yes" /\ UNCHANGED key
            /\ UNCHANGED <<sem, asleepK, a, timed, waiting, lock, woken, round>>
\* semasleep
Ask == /\ d \in {"ask", "ask2"}
       /\ sem' = IF Debt THEN sem - 1 ELSE sem
       /\ d' = IF d = "ask" THEN "sleep" ELSE "sleep2"
       /\ UNCHANGED <<key, asleepK, a, timed, waiting, lock, woken, ret, round>>
Has == IF Debt THEN sem >= 0 ELSE sem > 0
Consume == sem' = IF Debt THEN sem ELSE sem - 1
Block == /\ d \in {"sleep", "sleep2"} /\ ~Has /\ ~asleepK /\ asleepK' = TRUE
         /\ UNCHANGED <<key, sem, d, a, timed, waiting, lock, woken, ret, round>>
Acquired == /\ d \in {"sleep", "sleep2"} /\ Has /\ ~asleepK /\ Consume
            /\ ret' = "yes" /\ d' = "return"
            /\ UNCHANGED <<key, asleepK, a, timed, waiting, lock, woken, round>>
SSpurious == /\ d \in {"sleep", "sleep2"} /\ asleepK /\ OS # "event" /\ asleepK' = FALSE
             /\ UNCHANGED <<key, sem, d, a, timed, waiting, lock, woken, ret, round>>
\* the timeout expires, even if the wakeup has already arrived
STimeout == /\ d = "sleep" /\ timed /\ asleepK' = FALSE
            /\ (OS = "event" => ~Has)     \* WaitFor... prefers the event
            /\ IF OS = "futexsema" /\ sem >= 0
                 THEN d' = "return" /\ ret' = "yes" /\ UNCHANGED sem
                 ELSE /\ d' = "cancel" /\ UNCHANGED ret
                      /\ sem' = IF OS = "futexsema" THEN sem + 1 ELSE sem
            /\ UNCHANGED <<key, a, timed, waiting, lock, woken, round>>
Cancel == /\ d = "cancel"
          /\ IF key = "m" THEN key' = "0" /\ ret' = "no" /\ d' = "return"
             ELSE /\ UNCHANGED key
                  /\ IF Variant = "no_consume" THEN d' = "return" /\ ret' = "yes"
                     ELSE d' = "ask2" /\ UNCHANGED ret
          /\ UNCHANGED <<sem, asleepK, a, timed, waiting, lock, woken, round>>
\* sysmon: holding the lock, clears sysmonwait and the note
DReturn == /\ d = "return" /\ lock = "free"
           /\ waiting' = FALSE /\ key' = "0" /\ d' = "start" /\ round' = round + 1
           /\ UNCHANGED <<sem, asleepK, a, timed, lock, woken, ret>>

\* ---- the waker: all under sched.lock ----
A1 == /\ a = "idle" /\ lock = "free" /\ waiting /\ lock' = "a"
      /\ waiting' = FALSE /\ a' = "swap"
      /\ UNCHANGED <<key, sem, asleepK, d, timed, woken, ret, round>>
A2 == /\ a = "swap" /\ key' = "1" /\ woken' = TRUE
      /\ a' = IF OS = "futex" \/ key = "m" THEN "call" ELSE "release"
      /\ UNCHANGED <<sem, asleepK, d, timed, waiting, lock, ret, round>>
A3 == /\ a = "call" /\ a' = "release"
      /\ sem' = CASE OS = "futex" -> sem [] OS = "event" -> 1 [] OTHER -> sem + 1
      /\ asleepK' = IF Debt /\ sem' # 0 THEN asleepK   \* only calls the kernel if v == 0
                    ELSE FALSE
      /\ d' = IF OS = "futex" /\ asleepK THEN "fread" ELSE d
      /\ UNCHANGED <<key, timed, waiting, lock, woken, ret, round>>
A4 == /\ a = "release" /\ lock' = "free" /\ a' = "idle"
      /\ UNCHANGED <<key, sem, asleepK, d, timed, waiting, woken, ret, round>>

D == DStart \/ FRead \/ FSleep \/ FEnd \/ Register \/ Ask \/ Block \/ Acquired \/ Cancel \/ DReturn
A == A2 \/ A3 \/ A4
Finished == round > Rounds /\ d = "start" /\ UNCHANGED vars
Next == D \/ A \/ A1 \/ FTimeout \/ FSpurious \/ SSpurious \/ STimeout \/ Finished
Spec == Init /\ [][Next]_vars /\ SF_vars(D) /\ WF_vars(A)
        /\ SF_vars(FTimeout) /\ SF_vars(STimeout)

NoDoubleWakeup == a = "swap" => key # "1"              \* throw double wakeup
CorrectReturn == (d = "return" /\ ret = "yes") => woken  \* does not wake without a wakeup
NoLeftover == d = "start" => (sem = 0 /\ (key = "0"))  \* nothing carries over to the next round
WakeupWakes == (a = "release") ~> (d \in {"return", "start"})
TimeoutExpires == (timed /\ d \in {"fsleep", "sleep"}) ~> (d \in {"return", "start"})
=============================================================================
