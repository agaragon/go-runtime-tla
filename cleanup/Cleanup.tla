------------------------------- MODULE Cleanup -------------------------------
(* The Go GC: from the sweep to running the cleanups registered with
   runtime.AddCleanup, while GOMAXPROCS may change in the middle of the sweep.

   Code described: golang/go @ 371ba8d4, src/runtime
     mgcsweep.go  activeSweep.begin 159, end 173, markDrained 204, sweepone 383
     mcleanup.go  take 349, enqueueOn 476, dequeue 507, flush 546
     mgc.go       gcMarkTermination 1521-1619 and 1708, gcSweep 2102
     mcache.go    prepareForSweep 369
     proc.go      stopTheWorldGC 1595, p.destroy 6095, procresize 6192

   The sweep runs with m.locks > 0, so the world does not stop in the middle of
   it: a sweeping P is modeled as the agent itself. The mark is abstracted
   away: all that matters here is which cleanups the sweep finds.          *)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS MaxP,      \* largest GOMAXPROCS
          Spans,     \* spans swept by the sweepers; each has 1 cleanup
          MaxCycles,
          Cap,       \* cleanups that fit in a block
          Variant    \* "current" or "destroy_before_3cea2ef"
None == 0
AllP == 1..MaxP
Kind == Spans \cup {"cache"}   \* "cache": a stale span held in some P's mcache

VARIABLES
  nproc,             \* GOMAXPROCS; allp = 1..nproc
  unswept,           \* spans in the sweep queue
  staleCache,        \* Ps whose mcache has not gone through prepareForSweep yet
  hasCleanup,        \* the P whose stale mcache has a cleanup
  active, drained,   \* sweep.active.state: counter and "drained" bit
  local,             \* pp.cleanups: a sequence of cleanups, or NoBlock
  full,              \* gcCleanups.full (each block as many times as it appears)
  workUnits, flushed,
  pc, span,          \* each P's agent
  acc, i,            \* flush: accumulated block (cb) and loop index
  gc, gcp,           \* GC phase, and the P running mark termination
  cycle, done, queued, qLocal, qGlobal   \* history and counters

vars == <<nproc, unswept, staleCache, hasCleanup, active, drained, local, full,
          workUnits, flushed, pc, span, acc, i, gc, gcp, cycle, done, queued, qLocal, qGlobal>>
NoBlock == << <<0, "no block">> >>
sweepVars == <<unswept, staleCache, hasCleanup, active, drained>>
queueVars == <<local, full, workUnits, flushed, done, queued, qLocal, qGlobal>>
fl == <<acc, i>>
gcv == <<gc, gcp, cycle, nproc>>

Init == /\ nproc = MaxP /\ unswept = {} /\ staleCache = {} /\ hasCleanup = None
        /\ active = 0 /\ drained = TRUE
        /\ local = [p \in AllP |-> NoBlock] /\ full = <<>> /\ workUnits = 0
        /\ flushed = TRUE /\ pc = [p \in AllP |-> "idle"] /\ span = [p \in AllP |-> "-"]
        /\ acc = NoBlock /\ i = 0 /\ gc = "off" /\ gcp = None /\ cycle = 0
        /\ done = {} /\ queued = {} /\ qLocal = [p \in AllP |-> 0] /\ qGlobal = 0

Goto(p, l) == pc' = [pc EXCEPT ![p] = l]
Allp == 1..nproc
Quiescent == \A p \in AllP : pc[p] = "idle"    \* the STW waits for non-preemptible sections

\* enqueueOn(p, c)
Enqueue(p, c) ==
  LET b == IF local[p] = NoBlock THEN <<c>> ELSE Append(local[p], c) IN
    /\ flushed' = IF local[p] = NoBlock THEN FALSE ELSE flushed
    /\ IF Len(b) = Cap
         THEN /\ full' = Append(full, b) /\ workUnits' = workUnits + 1
              /\ local' = [local EXCEPT ![p] = NoBlock]
         ELSE /\ local' = [local EXCEPT ![p] = b] /\ UNCHANGED <<full, workUnits>>
    /\ queued' = queued \cup {c} /\ qLocal' = [qLocal EXCEPT ![p] = @ + 1]
    /\ UNCHANGED <<done, qGlobal>>

----------------------------------------------------------------------------
\* sweepone: begin, take a span, sweep, end
Begin(p) == /\ p \in Allp /\ pc[p] = "idle" /\ gc = "off" /\ ~drained
            /\ active' = active + 1 /\ Goto(p, "take")
            /\ UNCHANGED <<unswept, staleCache, hasCleanup, drained, span, queueVars, fl, gcv>>
Take(p) == /\ pc[p] = "take"
           /\ IF unswept = {} THEN Goto(p, "drain") /\ UNCHANGED <<unswept, span>>
              ELSE \E s \in unswept : /\ unswept' = unswept \ {s}
                                      /\ span' = [span EXCEPT ![p] = s] /\ Goto(p, "sweep")
           /\ UNCHANGED <<staleCache, hasCleanup, active, drained, queueVars, fl, gcv>>
Sweep(p) == /\ pc[p] = "sweep" /\ Enqueue(p, <<cycle, span[p]>>)
            /\ span' = [span EXCEPT ![p] = "-"] /\ Goto(p, "end")
            /\ UNCHANGED <<sweepVars, fl, gcv>>
Drain(p) == /\ pc[p] = "drain" /\ drained' = TRUE /\ Goto(p, "end")
            /\ UNCHANGED <<unswept, staleCache, hasCleanup, active, span, queueVars, fl, gcv>>
\* activeSweep.end: the last sweeper, with the queue drained, does the flush
End(p) == /\ pc[p] = "end" /\ active' = active - 1
          /\ IF active = 1 /\ drained THEN Goto(p, "flush") /\ i' = 1 /\ acc' = NoBlock
                                      ELSE Goto(p, "idle") /\ UNCHANGED fl
          /\ UNCHANGED <<unswept, staleCache, hasCleanup, drained, span, queueVars, gcv>>

\* flush: one P of allp per step, merging partial blocks (cb.take(b))
Flush(p) ==
  /\ pc[p] = "flush" /\ i <= nproc /\ i' = i + 1
  /\ LET b == local[i]
         k == IF Cap - Len(acc) < Len(b) THEN Cap - Len(acc) ELSE Len(b)
         cb == acc \o SubSeq(b, Len(b) - k + 1, Len(b))
         rest == SubSeq(b, 1, Len(b) - k) IN
       IF b = NoBlock THEN UNCHANGED <<acc, local, full, workUnits>>
       ELSE /\ local' = [local EXCEPT ![i] = NoBlock]
            /\ IF acc = NoBlock THEN acc' = b /\ UNCHANGED <<full, workUnits>>
               ELSE IF Len(cb) = Cap
                 THEN full' = Append(full, cb) /\ workUnits' = workUnits + 1 /\ acc' = rest
                 ELSE acc' = cb /\ UNCHANGED <<full, workUnits>>
  /\ UNCHANGED <<sweepVars, pc, span, gcv, flushed, done, queued, qLocal, qGlobal>>
FlushEnd(p) ==
  /\ pc[p] = "flush" /\ i > nproc
  /\ IF acc = NoBlock THEN UNCHANGED <<full, workUnits>>
                      ELSE full' = Append(full, acc) /\ workUnits' = workUnits + 1
  /\ flushed' = TRUE /\ acc' = NoBlock /\ i' = 0 /\ Goto(p, "idle")
  /\ UNCHANGED <<sweepVars, span, gcv, local, done, queued, qLocal, qGlobal>>

----------------------------------------------------------------------------
\* gcStart to gcMarkTermination. finishsweep_m requires a complete sweep.
\* gcSweep resets sweep.active; mark termination enters as a sweeper (1521).
NewCycle == /\ gc = "off" /\ cycle < MaxCycles /\ Quiescent /\ drained /\ active = 0
            /\ cycle' = cycle + 1 /\ gc' = "caches" /\ gcp' \in Allp
            /\ unswept' = Spans /\ staleCache' = Allp /\ hasCleanup' \in Allp
            /\ drained' = FALSE /\ active' = 1
            /\ UNCHANGED <<nproc, pc, span, queueVars, fl>>
\* With the world running again, sweepers overlap the rest of mark termination
BeginInMarkTerm(p) == /\ gc = "caches" /\ p \in Allp /\ p /= gcp /\ pc[p] = "idle"
                      /\ p \notin staleCache       \* a P cleans its mcache before allocating
                      /\ ~drained /\ active' = active + 1 /\ Goto(p, "take")
                      /\ UNCHANGED <<unswept, staleCache, hasCleanup, drained, span, queueVars, fl, gcv>>
\* forEachP(prepareForSweep): the stale span is swept without a sweepLocker
CleanCache(p) == /\ gc = "caches" /\ p \in staleCache /\ pc[p] = "idle"
                 /\ staleCache' = staleCache \ {p}
                 /\ IF hasCleanup = p THEN Enqueue(p, <<cycle, "cache">>) ELSE UNCHANGED queueVars
                 /\ UNCHANGED <<unswept, hasCleanup, active, drained, pc, span, fl, gcv>>
\* mark termination's sweep.active.end(sl), and semrelease(&gcsema)
EndMarkTerm == /\ gc = "caches" /\ staleCache = {} /\ pc[gcp] = "idle"
               /\ Goto(gcp, "end") /\ gc' = "releasing"
               /\ UNCHANGED <<nproc, gcp, cycle, sweepVars, span, queueVars, fl>>
ReleaseGcsema == /\ gc = "releasing" /\ pc[gcp] = "idle" /\ gc' = "off" /\ gcp' = None
                 /\ UNCHANGED <<nproc, cycle, sweepVars, pc, span, queueVars, fl>>

\* runtime.GOMAXPROCS(n): stopTheWorldGC waits for gcsema, which the GC releases
\* BEFORE the sweep ends. procresize calls destroy on the surplus Ps.
Shrink(n) ==
  LET dead == (n + 1)..nproc
      sum[S \in SUBSET AllP] == IF S = {} THEN 0
            ELSE LET x == CHOOSE x \in S : TRUE IN qLocal[x] + sum[S \ {x}]
      blocks[k \in 0..MaxP] == IF k = 0 THEN <<>>
             ELSE IF k \in dead /\ local[k] /= NoBlock
                  THEN Append(blocks[k-1], local[k]) ELSE blocks[k-1] IN
    /\ gc = "off" /\ Quiescent /\ n /= nproc /\ nproc' = n
    /\ IF Variant = "destroy_before_3cea2ef" THEN UNCHANGED <<local, full, workUnits>>
       ELSE /\ full' = full \o blocks[MaxP]
            /\ workUnits' = workUnits + Len(blocks[MaxP])
            /\ local' = [p \in AllP |-> IF p \in dead THEN NoBlock ELSE local[p]]
    /\ qGlobal' = qGlobal + sum[dead]
    /\ qLocal' = [p \in AllP |-> IF p \in dead THEN 0 ELSE qLocal[p]]
    /\ UNCHANGED <<sweepVars, flushed, done, queued, pc, span, fl, gc, gcp, cycle>>

\* Cleanup goroutine: tryTakeWork and pop (a LIFO stack)
Execute == /\ workUnits > 0 /\ full /= <<>>
           /\ workUnits' = workUnits - 1 /\ full' = SubSeq(full, 1, Len(full) - 1)
           /\ done' = done \cup {full[Len(full)][k] : k \in 1..Len(full[Len(full)])}
           /\ UNCHANGED <<sweepVars, local, flushed, queued, qLocal, qGlobal, pc, span, fl, gcv>>

Sweeper(p) == Take(p) \/ Sweep(p) \/ Drain(p) \/ End(p) \/ Flush(p) \/ FlushEnd(p)
Next == \/ \E p \in AllP : Begin(p) \/ BeginInMarkTerm(p) \/ Sweeper(p) \/ CleanCache(p)
        \/ NewCycle \/ EndMarkTerm \/ ReleaseGcsema \/ Execute
        \/ \E n \in AllP : Shrink(n)
Spec == /\ Init /\ [][Next]_vars
        /\ \A p \in AllP : WF_vars(Sweeper(p)) /\ WF_vars(CleanCache(p))
        /\ SF_vars(\E p \in AllP : Begin(p))       \* bgsweep eventually runs
        /\ WF_vars(EndMarkTerm) /\ WF_vars(ReleaseGcsema) /\ WF_vars(Execute)

----------------------------------------------------------------------------
\* A cleanup block is never stranded on a P outside allp
NoneStranded == \A p \in AllP : p > nproc => local[p] = NoBlock
\* Sweep complete and flush done: no P holds a partial block
FlushComplete == (gc = "off" /\ drained /\ active = 0 /\ Quiescent) =>
                    (flushed /\ \A p \in AllP : local[p] = NoBlock)
\* "Guaranteed to be non-nil" in dequeue (line 510)
PopNonNil == workUnits = Len(full)
\* finishsweep_m: no sweeper of one generation leaks into the next
NoUnderflow == active \in 0..(MaxP + 1)
\* readQueueStats: the counters add up to what was enqueued
CountsMatch == LET s[k \in 0..MaxP] == IF k = 0 THEN 0 ELSE qLocal[k] + s[k-1]
               IN qGlobal + s[MaxP] = Cardinality(queued)
\* Every cleanup found by the sweep eventually runs
AllExecute == \A c \in (1..MaxCycles) \X Kind : (c \in queued) ~> (c \in done)
\* Extra question (the code does not promise this): can flush publish an empty block?
NoEmptyBlock == \A k \in 1..Len(full) : full[k] /= <<>>
=============================================================================
