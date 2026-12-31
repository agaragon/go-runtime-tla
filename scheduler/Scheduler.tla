------------------------------ MODULE Scheduler ------------------------------
(* The Go scheduler: how the runtime stops the world (stopTheWorldWithSema) and
   asks every P for a safe point (forEachP) while threads enter and leave
   syscalls and sysmon retakes Ps.

   Code described: golang/go @ 371ba8d4, src/runtime/proc.go
     stopTheWorldWithSema 1651   forEachPInternal   2218   runSafePointFn 2330
     handoffp             3235   gcstopm            3400   execute        3435
     findRunnable         3503   reentersyscall     4741   HandleGCWait   4893
     exitsyscall          5021   exitsyscallTryGetP 5171   exitsyscallNoP 5205
     retake               6792   setBlockOnExitSyscall 6912   preemptall  7005

   Each action is one atomic access, or one sched.lock critical section.
   See the README for what was left out.                                   *)
EXTENDS Naturals, FiniteSets, Sequences, TLC

CONSTANTS Ms,        \* threads (each with its own goroutine)
          Ps,        \* Ps, not counting the coordinator's P
          None,
          Variant,   \* "current", or the name of a defective version
          SysmonFair,   \* TRUE: sysmon keeps trying to retake every P
          Operations    \* what the coordinator does: "stw", "forEachP" or both

Coord  == "coord"    \* the caller of stopTheWorld / forEachP (holds worldsema)
Sysmon == "sysmon"
N == Cardinality(Ps)

VARIABLES
  pstat, pm, pidle,          \* p.status, p.m, the sched.pidle list
  spf, ran,                  \* p.runSafePointFn; how many times fn ran on the P
  mpc, mp, mx, mv,           \* program point, m.p, local P, local victim
  gst, scan, oldp, preempt,  \* g status, owner of the _Gscan bit, m.oldp, g.preempt
  lock, gcwaiting, stopwait, stopnote, spwait, spnote,       \* sched.*
  cpc, todo, cx, cv, cwait,  \* coordinator
  ypc, yx, yv                \* sysmon

pv == <<pstat, pm, pidle, spf, ran>>
mvv == <<mpc, mp, mx, mv, gst, scan, oldp, preempt>>
sv == <<lock, gcwaiting, stopwait, stopnote, spwait, spnote>>
co == <<cpc, todo, cx, cv, cwait>>
yy == <<ypc, yx, yv>>
vars == <<pv, mvv, sv, co, yy>>

Init ==
  /\ pstat = [p \in Ps |-> "idle"] /\ pm = [p \in Ps |-> None] /\ pidle = Ps
  /\ spf = [p \in Ps |-> 0] /\ ran = [p \in Ps |-> 0]
  /\ mpc = [m \in Ms |-> "parked"] /\ mp = [m \in Ms |-> None]
  /\ mx = [m \in Ms |-> None] /\ mv = [m \in Ms |-> None]
  /\ gst = [m \in Ms |-> "runnable"] /\ scan = [m \in Ms |-> None]
  /\ oldp = [m \in Ms |-> None] /\ preempt = [m \in Ms |-> FALSE]
  /\ lock = None /\ gcwaiting = FALSE /\ stopwait = 0 /\ stopnote = FALSE
  /\ spwait = 0 /\ spnote = FALSE
  /\ cpc = "c0" /\ todo = {} /\ cx = None /\ cv = None /\ cwait = FALSE
  /\ ypc = "y0" /\ yx = None /\ yv = None

----------------------------------------------------------------------------
(* setBlockOnExitSyscall(p): reads p.m and g.status without a lock; tries the
   _Gscan bit with a CAS; rechecks that M and P are still linked.           *)
ReadsSyscall(p)  == pstat[p] = "running" /\ pm[p] /= None /\ gst[pm[p]] = "syscall"
CASok(v)      == gst[v] = "syscall" /\ scan[v] = None
Recheck(v, p) == mp[v] = p \/ Variant = "no_recheck"

\* releaseP: unlinks the P from the thread in a syscall
ReleaseP(p, v, new) == /\ pm' = [pm EXCEPT ![p] = None]
                       /\ mp' = [mp EXCEPT ![v] = None]
                       /\ pstat' = [pstat EXCEPT ![p] = new]

DecStop  == /\ stopwait' = stopwait - 1
            /\ stopnote' = (stopnote \/ stopwait = 1)
DecSafe  == /\ spwait' = spwait - 1
            /\ spnote' = (spnote \/ spwait = 1)

(* handoffp(p): startm gives the P to a parked M, or the P goes idle.       *)
Handoff(p) ==
  /\ lock = None
  /\ \/ \E m \in Ms : /\ mpc[m] = "parked"
                      /\ mpc' = [mpc EXCEPT ![m] = "wk"]
                      /\ mx'  = [mx EXCEPT ![m] = p]
                      /\ UNCHANGED <<pstat, pidle, spf, ran, stopwait, stopnote, spwait, spnote>>
     \/ /\ gcwaiting
        /\ pstat' = [pstat EXCEPT ![p] = "gcstop"] /\ DecStop
        /\ UNCHANGED <<mpc, mx, pidle, spf, ran, spwait, spnote>>
     \/ /\ ~gcwaiting
        /\ pidle' = pidle \cup {p}
        /\ IF spf[p] = 1
             THEN /\ spf' = [spf EXCEPT ![p] = 0]
                  /\ ran' = [ran EXCEPT ![p] = @ + 1]
                  /\ DecSafe
             ELSE UNCHANGED <<spf, ran, spwait, spnote>>
        /\ UNCHANGED <<mpc, mx, pstat, stopwait, stopnote>>

----------------------------------------------------------------------------
(* Threads *)
Goto(m, l) == mpc' = [mpc EXCEPT ![m] = l]

\* Choices made by the program: nothing forces them to happen (no fairness).
MSyscall(m) == /\ mpc[m] = "user" /\ Goto(m, "ent1")
               /\ UNCHANGED <<pv, mp, mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MReturns(m) == /\ mpc[m] = "sys" /\ Goto(m, "ex1")
               /\ UNCHANGED <<pv, mp, mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MBlocks(m) == /\ mpc[m] = "user" /\ Goto(m, "sched")
              /\ gst' = [gst EXCEPT ![m] = "runnable"]
              /\ UNCHANGED <<pv, mp, mx, mv, scan, oldp, preempt, sv, co, yy>>
MWakes(m) == /\ mpc[m] = "parked" /\ lock = None
             /\ \E p \in pidle : /\ pidle' = pidle \ {p}
                                 /\ mx' = [mx EXCEPT ![m] = p]
             /\ Goto(m, "wk")
             /\ UNCHANGED <<pstat, pm, spf, ran, mp, mv, gst, scan, oldp, preempt, sv, co, yy>>
\* findRunnable found no work: gives the P back (line 3707)
MIdle(m) == /\ mpc[m] = "sched2" /\ lock = None
            /\ IF gcwaiting \/ (spf[mp[m]] = 1 /\ Variant /= "idle_no_check")
                 THEN Goto(m, "sched") /\ UNCHANGED <<pv, mp>>
                 ELSE /\ Goto(m, "parked")
                      /\ pidle' = pidle \cup {mp[m]}
                      /\ pstat' = [pstat EXCEPT ![mp[m]] = "idle"]
                      /\ pm' = [pm EXCEPT ![mp[m]] = None]
                      /\ mp' = [mp EXCEPT ![m] = None]
                      /\ UNCHANGED <<spf, ran>>
            /\ UNCHANGED <<mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MFree(m) == MSyscall(m) \/ MReturns(m) \/ MBlocks(m) \/ MWakes(m) \/ MIdle(m)

\* Preemption request honored
MPreempt(m) == /\ mpc[m] = "user" /\ preempt[m] /\ Goto(m, "sched")
               /\ gst' = [gst EXCEPT ![m] = "runnable"]
               /\ UNCHANGED <<pv, mp, mx, mv, scan, oldp, preempt, sv, co, yy>>

\* acquirep
MAcquire(m) == /\ mpc[m] \in {"wk", "exA"}
               /\ LET p == mx[m] IN
                    /\ mp' = [mp EXCEPT ![m] = p]
                    /\ pm' = [pm EXCEPT ![p] = m]
                    /\ pstat' = [pstat EXCEPT ![p] = "running"]
               /\ mx' = [mx EXCEPT ![m] = None]
               /\ Goto(m, IF mpc[m] = "wk" THEN "sched" ELSE "user")
               /\ UNCHANGED <<pidle, spf, ran, mv, gst, scan, oldp, preempt, sv, co, yy>>

\* runSafePointFn: CAS from 1 to 0 and fn(p); then the count under sched.lock
RunFn(m, after, otherwise) ==
  IF spf[mp[m]] = 1
    THEN /\ spf' = [spf EXCEPT ![mp[m]] = 0]
         /\ ran' = [ran EXCEPT ![mp[m]] = @ + 1]
         /\ Goto(m, after)
    ELSE Goto(m, otherwise) /\ UNCHANGED <<spf, ran>>

MSched(m) == /\ mpc[m] = "sched"
             /\ IF gcwaiting THEN Goto(m, "stop1") /\ UNCHANGED <<spf, ran>>
                             ELSE RunFn(m, "spS", "sched2")
             /\ UNCHANGED <<pstat, pm, pidle, mp, mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MEnterFn(m) == /\ mpc[m] = "ent1" /\ RunFn(m, "spE", "ent2")
               /\ UNCHANGED <<pstat, pm, pidle, mp, mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MExec2(m) == /\ mpc[m] = "exec2" /\ RunFn(m, "spX", "user")
             /\ UNCHANGED <<pstat, pm, pidle, mp, mx, mv, gst, scan, oldp, preempt, sv, co, yy>>
MCount(m) == /\ mpc[m] \in {"spS", "spE", "spX"} /\ lock = None
             /\ DecSafe
             /\ Goto(m, CASE mpc[m] = "spS" -> "sched2"
                          [] mpc[m] = "spE" -> "ent2" [] OTHER -> "user")
             /\ UNCHANGED <<pv, mp, mx, mv, gst, scan, oldp, preempt, lock, gcwaiting,
                            stopwait, stopnote, co, yy>>
MExec(m) == /\ mpc[m] = "sched2" /\ Goto(m, "exec2")
            /\ gst' = [gst EXCEPT ![m] = "running"]
            /\ preempt' = [preempt EXCEPT ![m] = FALSE]
            /\ UNCHANGED <<pv, mp, mx, mv, scan, oldp, sv, co, yy>>

\* gcstopm: releasep, then the count under sched.lock
MStop1(m) == /\ mpc[m] = "stop1" /\ Goto(m, "stop2")
             /\ mx' = [mx EXCEPT ![m] = mp[m]]
             /\ ReleaseP(mp[m], m, "idle")
             /\ UNCHANGED <<pidle, spf, ran, mv, gst, scan, oldp, preempt, sv, co, yy>>
MStop2(m) == /\ mpc[m] = "stop2" /\ lock = None /\ Goto(m, "parked")
             /\ pstat' = [pstat EXCEPT ![mx[m]] = "gcstop"]
             /\ mx' = [mx EXCEPT ![m] = None]
             /\ DecStop
             /\ UNCHANGED <<pm, pidle, spf, ran, mp, mv, gst, scan, oldp, preempt, lock,
                            gcwaiting, spwait, spnote, co, yy>>

\* reentersyscall: reads gcwaiting (4820) and only then changes the status (4836)
MEnt2(m) == /\ mpc[m] = "ent2"
            /\ oldp' = [oldp EXCEPT ![m] = mp[m]]
            /\ Goto(m, IF gcwaiting THEN "ent2b" ELSE "ent3")
            /\ UNCHANGED <<pv, mp, mx, mv, gst, scan, preempt, sv, co, yy>>
MEnt2b(m) == /\ mpc[m] = "ent2b" /\ lock = None /\ Goto(m, "ent3")
             /\ IF stopwait > 0 THEN ReleaseP(mp[m], m, "gcstop") /\ DecStop
                                ELSE UNCHANGED <<pm, mp, pstat, stopwait, stopnote>>
             /\ UNCHANGED <<pidle, spf, ran, mx, mv, gst, scan, oldp, preempt, lock,
                            gcwaiting, spwait, spnote, co, yy>>
MEnt3(m) == /\ mpc[m] = "ent3" /\ scan[m] = None /\ Goto(m, "sys")
            /\ gst' = [gst EXCEPT ![m] = "syscall"]
            /\ UNCHANGED <<pv, mp, mx, mv, scan, oldp, preempt, sv, co, yy>>

\* exitsyscall
MEx1(m) == /\ mpc[m] = "ex1" /\ scan[m] = None /\ Goto(m, "ex2")
           /\ gst' = [gst EXCEPT ![m] = "running"]
           /\ UNCHANGED <<pv, mp, mx, mv, scan, oldp, preempt, sv, co, yy>>
MEx2(m) == /\ mpc[m] = "ex2"
           /\ IF mp[m] /= None THEN Goto(m, "user") /\ UNCHANGED mv
              ELSE IF ReadsSyscall(oldp[m])
                THEN Goto(m, "ex3") /\ mv' = [mv EXCEPT ![m] = pm[oldp[m]]]
                ELSE Goto(m, "ex4") /\ UNCHANGED mv
           /\ UNCHANGED <<pv, mp, mx, gst, scan, oldp, preempt, sv, co, yy>>
MEx3(m) == /\ mpc[m] = "ex3"
           /\ IF CASok(mv[m]) THEN Goto(m, "ex3b") /\ scan' = [scan EXCEPT ![mv[m]] = m]
                                   /\ UNCHANGED mv
                              ELSE Goto(m, "ex4") /\ mv' = [mv EXCEPT ![m] = None]
                                   /\ UNCHANGED scan
           /\ UNCHANGED <<pv, mp, mx, gst, oldp, preempt, sv, co, yy>>
MEx3b(m) == /\ mpc[m] = "ex3b"
            /\ IF Recheck(mv[m], oldp[m])
                 THEN /\ ReleaseP(oldp[m], mv[m], "idle") /\ Goto(m, "ex3c")
                      /\ UNCHANGED <<scan, mv>>
                 ELSE /\ scan' = [scan EXCEPT ![mv[m]] = None] /\ Goto(m, "ex4")
                      /\ mv' = [mv EXCEPT ![m] = None] /\ UNCHANGED <<pm, mp, pstat>>
            /\ UNCHANGED <<pidle, spf, ran, mx, gst, oldp, preempt, sv, co, yy>>
MEx3c(m) == /\ mpc[m] = "ex3c" /\ Goto(m, "exA")
            /\ scan' = [scan EXCEPT ![mv[m]] = None]
            /\ mv' = [mv EXCEPT ![m] = None]
            /\ mx' = [mx EXCEPT ![m] = oldp[m]]
            /\ UNCHANGED <<pv, mp, gst, oldp, preempt, sv, co, yy>>
MEx4(m) == /\ mpc[m] = "ex4" /\ lock = None
           /\ IF pidle /= {}
                THEN \E p \in pidle : /\ pidle' = pidle \ {p} /\ Goto(m, "exA")
                                      /\ mx' = [mx EXCEPT ![m] = p] /\ UNCHANGED gst
                ELSE /\ Goto(m, "parked") /\ gst' = [gst EXCEPT ![m] = "runnable"]
                     /\ UNCHANGED <<pidle, mx>>
           /\ UNCHANGED <<pstat, pm, spf, ran, mp, mv, scan, oldp, preempt, sv, co, yy>>

MRuntime(m) == \/ MPreempt(m) \/ MAcquire(m) \/ MSched(m) \/ MEnterFn(m) \/ MExec2(m)
               \/ MCount(m) \/ MExec(m) \/ MStop1(m) \/ MStop2(m)
               \/ MEnt2(m) \/ MEnt2b(m) \/ MEnt3(m) \/ MEx1(m) \/ MEx2(m)
               \/ MEx3(m) \/ MEx3b(m) \/ MEx3c(m) \/ MEx4(m)

----------------------------------------------------------------------------
(* Coordinator: freely alternates between stopTheWorld and forEachP *)
CGoto(l) == cpc' = l
PreemptAll == preempt' = [m \in Ms |->
     preempt[m] \/ (mp[m] /= None /\ gst[m] = "running" /\ pstat[mp[m]] = "running")]

\* ---- stopTheWorldWithSema ----
S1 == /\ cpc = "c0" /\ lock = None /\ lock' = Coord /\ stopwait' = N /\ CGoto("s1")
      /\ UNCHANGED <<pv, mvv, gcwaiting, stopnote, spwait, spnote, todo, cx, cv, cwait, yy>>
S1b == /\ cpc = "s1" /\ gcwaiting' = TRUE /\ todo' = Ps /\ CGoto("s2")
       /\ UNCHANGED <<pv, mvv, lock, stopwait, stopnote, spwait, spnote, cx, cv, cwait, yy>>

\* The loop "for pp := range allp { setBlockOnExitSyscall(pp) ... }".
\* phase: "s2" (holding the lock), "s5" (the new STW loop), "f5" (forEachP)
Loop == {"s2", "s5", "f5"}
L(f, s) == f \o s
CRead(f) == /\ cpc = f /\ \E p \in todo :
                /\ todo' = todo \ {p}
                /\ IF ReadsSyscall(p) /\ (f = "f5" => spf[p] = 1)
                     THEN cx' = p /\ cv' = pm[p] /\ CGoto(L(f, "a"))
                     ELSE UNCHANGED <<cx, cv, cpc>>
            /\ UNCHANGED <<pv, mvv, sv, cwait, yy>>
CCas(f) == /\ cpc = L(f, "a")
           /\ IF CASok(cv) THEN /\ scan' = [scan EXCEPT ![cv] = Coord] /\ CGoto(L(f, "b"))
                                /\ UNCHANGED <<cx, cv>>
                           ELSE CGoto(f) /\ cx' = None /\ cv' = None /\ UNCHANGED scan
           /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, oldp, preempt, sv, todo, cwait, yy>>
CTake(f) == /\ cpc = L(f, "b")
            /\ IF Recheck(cv, cx)
                 THEN /\ ReleaseP(cx, cv, IF f = "f5" THEN "idle" ELSE "gcstop")
                      /\ stopwait' = IF f = "s2" THEN stopwait - 1 ELSE stopwait
                      /\ CGoto(L(f, "c")) /\ UNCHANGED <<scan, cx, cv>>
                 ELSE /\ scan' = [scan EXCEPT ![cv] = None] /\ CGoto(f)
                      /\ cx' = None /\ cv' = None /\ UNCHANGED <<pm, mp, pstat, stopwait>>
            /\ UNCHANGED <<pidle, spf, ran, mpc, mx, mv, gst, oldp, preempt, lock, gcwaiting,
                           stopnote, spwait, spnote, todo, cwait, yy>>
CRelease(f) == /\ cpc = L(f, "c") /\ scan' = [scan EXCEPT ![cv] = None] /\ cv' = None
               /\ IF f = "s2" THEN CGoto(f) /\ cx' = None ELSE CGoto(L(f, "d")) /\ UNCHANGED cx
               /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, oldp, preempt, sv, todo, cwait, yy>>
\* STW: "lock; stopwait--; wait = stopwait > 0; unlock"
S5d == /\ cpc = "s5d" /\ lock = None /\ stopwait' = stopwait - 1 /\ cwait' = (stopwait > 1)
       /\ CGoto("s5") /\ cx' = None
       /\ UNCHANGED <<pv, mvv, lock, gcwaiting, stopnote, spwait, spnote, todo, cv, yy>>
\* forEachP: handoffp(p2)
F5d == /\ cpc = "f5d" /\ Handoff(cx) /\ CGoto("f5") /\ cx' = None
       /\ UNCHANGED <<pm, mp, mv, gst, scan, oldp, preempt, lock, gcwaiting, todo, cv, cwait, yy>>

S3 == /\ cpc = "s2" /\ todo = {}
      /\ pstat' = [p \in Ps |-> IF p \in pidle THEN "gcstop" ELSE pstat[p]]
      /\ stopwait' = stopwait - Cardinality(pidle) /\ pidle' = {}
      /\ cwait' = (stopwait' > 0) /\ lock' = None
      /\ CGoto(IF stopwait' > 0 THEN "s4" ELSE "s9")
      /\ UNCHANGED <<pm, spf, ran, mvv, gcwaiting, stopnote, spwait, spnote, todo, cx, cv, yy>>
S4 == /\ cpc = "s4" /\ PreemptAll
      /\ IF Variant = "stw_before_e2f51fb" THEN CGoto("s6") /\ UNCHANGED todo
                                           ELSE CGoto("s5") /\ todo' = Ps
      /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, scan, oldp, sv, cx, cv, cwait, yy>>
S5end == /\ cpc = "s5" /\ todo = {} /\ CGoto("s6")
         /\ UNCHANGED <<pv, mvv, sv, todo, cx, cv, cwait, yy>>
S6 == /\ cpc = "s6"
      /\ IF ~cwait THEN CGoto("s9") /\ UNCHANGED stopnote
         ELSE IF stopnote THEN CGoto("s9") /\ stopnote' = FALSE
         ELSE CGoto("s4") /\ UNCHANGED stopnote         \* 100us went by
      /\ UNCHANGED <<pv, mvv, lock, gcwaiting, stopwait, spwait, spnote, todo, cx, cv, cwait, yy>>
\* startTheWorldWithSema
S9 == /\ cpc = "s9" /\ lock = None /\ gcwaiting' = FALSE /\ CGoto("c0")
      /\ pstat' = [p \in Ps |-> "idle"] /\ pidle' = Ps /\ cwait' = FALSE
      /\ UNCHANGED <<pm, spf, ran, mvv, lock, stopwait, stopnote, spwait, spnote, todo, cx, cv, yy>>

\* ---- forEachPInternal ----
F1 == /\ cpc = "c0" /\ lock = None /\ lock' = Coord /\ spwait' = N /\ CGoto("f2") /\ todo' = Ps
      /\ ran' = [p \in Ps |-> 0]
      /\ UNCHANGED <<pstat, pm, pidle, spf, mvv, gcwaiting, stopwait, stopnote, spnote, cx, cv, cwait, yy>>
F2 == /\ cpc = "f2" /\ \E p \in todo : todo' = todo \ {p} /\ spf' = [spf EXCEPT ![p] = 1]
      /\ UNCHANGED <<pstat, pm, pidle, ran, mvv, sv, cpc, cx, cv, cwait, yy>>
F3 == /\ cpc = "f2" /\ todo = {}
      /\ LET idl == {p \in pidle : spf[p] = 1} IN
           /\ spf' = [p \in Ps |-> IF p \in idl THEN 0 ELSE spf[p]]
           /\ ran' = [p \in Ps |-> IF p \in idl THEN ran[p] + 1 ELSE ran[p]]
           /\ spwait' = spwait - Cardinality(idl)
           /\ cwait' = (spwait' > 0) /\ CGoto(IF spwait' > 0 THEN "f4" ELSE "f9")
           /\ todo' = Ps
      /\ lock' = None
      /\ UNCHANGED <<pstat, pm, pidle, mvv, gcwaiting, stopwait, stopnote, spnote, cx, cv, yy>>
F4 == /\ cpc = "f4" /\ PreemptAll /\ CGoto("f5")
      /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, scan, oldp, sv, todo, cx, cv, cwait, yy>>
F5end == /\ cpc = "f5" /\ todo = {} /\ CGoto("f6")
         /\ UNCHANGED <<pv, mvv, sv, todo, cx, cv, cwait, yy>>
F6 == /\ cpc = "f6"
      /\ IF spnote THEN CGoto("f9") /\ spnote' = FALSE /\ UNCHANGED todo
                   ELSE /\ CGoto("f4") /\ UNCHANGED spnote
                        \* before the fix, the syscall loop ran only once
                        /\ todo' = IF Variant = "fep_before_e2f51fb" THEN {} ELSE Ps
      /\ UNCHANGED <<pv, mvv, lock, gcwaiting, stopwait, stopnote, spwait, cx, cv, cwait, yy>>
F9 == /\ cpc = "f9" /\ CGoto("c0") /\ cwait' = FALSE /\ todo' = {}
      /\ UNCHANGED <<pv, mvv, sv, cx, cv, yy>>

CStep == \/ S1b \/ S3 \/ S4 \/ S5d \/ S5end \/ S6 \/ S9
         \/ F2 \/ F3 \/ F4 \/ F5d \/ F5end \/ F6 \/ F9
         \/ \E f \in Loop : CRead(f) \/ CCas(f) \/ CTake(f) \/ CRelease(f)
CStart == ("stw" \in Operations /\ S1) \/ ("forEachP" \in Operations /\ F1)

----------------------------------------------------------------------------
(* sysmon: retake *)
YRead(p) == /\ ypc = "y0" /\ ReadsSyscall(p) /\ yx' = p /\ yv' = pm[p] /\ ypc' = "y1"
            /\ UNCHANGED <<pv, mvv, sv, co>>
YCas == /\ ypc = "y1"
        /\ IF CASok(yv) THEN scan' = [scan EXCEPT ![yv] = Sysmon] /\ ypc' = "y2" /\ UNCHANGED <<yx, yv>>
                        ELSE ypc' = "y0" /\ yx' = None /\ yv' = None /\ UNCHANGED scan
        /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, oldp, preempt, sv, co>>
YTake == /\ ypc = "y2" /\ Recheck(yv, yx)
         /\ ReleaseP(yx, yv, "idle") /\ ypc' = "y3"
         /\ UNCHANGED <<pidle, spf, ran, mpc, mx, mv, gst, scan, oldp, preempt, sv, co, yx, yv>>
\* the recheck fails, or it is still too early to retake
YGiveUp == /\ ypc = "y2"
           /\ scan' = [scan EXCEPT ![yv] = None] /\ ypc' = "y0" /\ yx' = None /\ yv' = None
           /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, oldp, preempt, sv, co>>
YRelease == /\ ypc = "y3" /\ scan' = [scan EXCEPT ![yv] = None] /\ ypc' = "y4" /\ yv' = None
            /\ UNCHANGED <<pv, mpc, mp, mx, mv, gst, oldp, preempt, sv, co, yx>>
YHandoff == /\ ypc = "y4" /\ Handoff(yx) /\ ypc' = "y0" /\ yx' = None
            /\ UNCHANGED <<pm, mp, mv, gst, scan, oldp, preempt, lock, gcwaiting, co, yv>>
YStep == YCas \/ YTake \/ YGiveUp \/ YRelease \/ YHandoff

----------------------------------------------------------------------------
Next == \/ \E m \in Ms : MFree(m) \/ MRuntime(m)
        \/ CStart \/ CStep
        \/ (\E p \in Ps : YRead(p)) \/ YStep

(* Fairness: the runtime makes progress and a requested preemption is
   eventually honored. We do NOT assume that a syscall returns, nor that
   sysmon helps (it may be asleep during an STW). sysmon may find it too early
   and give the P back, but not forever: retake has a 10ms limit, counted per
   P (line 6865).                                                          *)
Fairness == /\ \A m \in Ms : WF_vars(MRuntime(m))
            /\ WF_vars(CStep) /\ WF_vars(YStep)
            /\ \A p \in Ps : SF_vars(YTake /\ yx = p)
            /\ SysmonFair => \A p \in Ps : SF_vars(YRead(p))
Spec == Init /\ [][Next]_vars /\ Fairness

----------------------------------------------------------------------------
(* What to check *)
\* The throw()s the runtime itself does at the end of an STW (lines 1780-1802)
WorldStopped == cpc = "s9" =>
   /\ stopwait = 0 /\ ~stopnote /\ pidle = {}
   /\ \A p \in Ps : pstat[p] = "gcstop" /\ pm[p] = None
   /\ \A m \in Ms : mp[m] = None /\ mpc[m] /= "user"
\* The throw()s at the end of forEachP (2304-2311), and fn runs exactly once per P
FnRan == cpc = "f9" =>
   /\ spwait = 0 /\ ~spnote
   /\ \A p \in Ps : spf[p] = 0 /\ ran[p] = 1
\* M and P point to each other, and a P has at most one owner
Links == /\ \A m \in Ms : mp[m] /= None => pm[mp[m]] = m
         /\ \A p \in Ps : pm[p] /= None => mp[pm[p]] = p
         /\ \A p \in pidle : pstat[p] = "idle" /\ pm[p] = None
         /\ \A m \in Ms : mpc[m] = "user" => mp[m] /= None
Counters == stopwait \in 0..N /\ spwait \in 0..N /\ (cpc = "c0" => ~stopnote /\ ~spnote)
Safety == WorldStopped /\ FnRan /\ Links /\ Counters

\* Liveness: the operation finishes even if some syscall never returns
STWFinishes     == (cpc = "s1") ~> (cpc = "s9")
ForEachPFinishes == (cpc = "f2") ~> (cpc = "f9")
\* Only for configs without liveness properties
Symmetry == Permutations(Ms) \cup Permutations(Ps)
=============================================================================
