# TLA+ models of parts of the Go runtime

Nine models of the Go runtime (scheduler, garbage collector, and the boundary with the operating
system), written from the source at commit
[`371ba8d4`](https://github.com/golang/go/commit/371ba8d4f3f1af045923d00f53984f48568b7818)
(December 30, 2026) and checked with TLC.

Each model describes one mechanism, states what the runtime promises, and lets TLC look for a
sequence of steps that breaks the promise. To tell whether "no violation" means anything, most
models also run with a known defect, taken from a recent bug fix or made up, and must find it.

## Read this first

- **"No violation" is not a proof that the runtime is correct.** It holds only for what each model
  describes, and only within the bounds in the table below.
- **The macOS case is still a suspicion.** It has only hung in a simulation on Linux, with an
  artificial delay. It has not been reproduced on a Mac.
- **The models were made with the help of Claude,** an AI model from Anthropic. If you see an
  abstraction that does not match the code, please open an issue.

## What came up

| Where | Problem | Status |
|---|---|---|
| Linux, macOS and the BSDs, with cgo | A thread created by C stops receiving preemption signals; stopping the world can then wait forever | **Reproduced** on Linux with Go 1.27.5 and with the commit above. Reported as [golang/go#84593](https://github.com/golang/go/issues/84593) |
| macOS | `syscall.Exec` can wait forever after a thread exits | Reported by TLC. Seen only in a **simulation** on Linux, with an artificial delay. No existing report found |
| Windows | The CPU profiler can hang process exit | Reported by TLC. Already known as [golang/go#83609](https://go.dev/issue/83609). Not reproduced here |

The cgo bug was found by reading the code in order to write the model. TLC confirmed it afterwards.

Scheduler, GC, internal mutex, notes and netpoll: no violation in the current code, within the
bounds in the table. The three-thread scheduler configuration was stopped at a 15-minute limit, with
the search incomplete.

## All runs

| Configuration | What it is | TLC result | States |
|---|---|---|---|
| **Current code** | | | |
| `CurrentSafety` | scheduler, 2 threads, 2 Ps | no violation | 1,480,295 |
| `CurrentThreeThreads` | scheduler, 3 threads, 2 Ps | **stopped, search incomplete**; no violation so far | 23,554,969 |
| `CurrentLivenessOneP` | scheduler, liveness, 2 threads, 1 P, STW and forEachP | no violation | 184,956 |
| `CurrentLivenessSTW` | scheduler, liveness, 2 threads, 2 Ps, STW only | no violation | 1,498,002 |
| `CurrentLivenessForEachP` | scheduler, liveness, 2 threads, 2 Ps, forEachP only | no violation | 2,774,259 |
| `CurrentThreePs` | cleanups, 3 Ps, 3 spans, 1 cycle | no violation | 533,289 |
| `CurrentTwoCycles` | cleanups, liveness, 2 Ps, 2 spans, 2 cycles | no violation | 498,712 |
| `SuspCurrent` | suspendG, liveness, 2 threads | no violation | 15,250 |
| **Calibration: code from before the bug fix** | | | |
| `CalibrateSTW` | `e2f51fb9`, STW | violation of `STWFinishes` | 144,372 |
| `CalibrateForEachP` | `e2f51fb9`, forEachP | violation of `ForEachPFinishes` | 193,300 |
| `CalibrateForEachPSysmon` | `e2f51fb9`, forEachP, relying on sysmon | no violation | 193,300 |
| `CalibrateInvariant` | `3cea2efd`, stranded block | violation of `NoneStranded` | 122 |
| `CalibrateNeverRuns` | `3cea2efd`, cleanup never runs | violation of `AllExecute` | 3,115 |
| `SuspCalibrate` | `d4fc38b7`, suspendG | violation of `AlwaysSuspends` | 14,156 |
| **Made-up defects** | | | |
| `MutantIdle` | idle P without looking at `runSafePointFn` | violation of `ForEachPFinishes` | 186,108 |
| `MutantNoRecheck` | takes the P without rechecking its owner | violation of `WorldStopped` | 10,396 |
| **OS boundary: current code** | | | |
| `CgoCurrentPending` | cgo, dropped signal | violation of `PendingIsTruthful` | 24 |
| `CgoCurrentLoop` | cgo, loop not interrupted | violation of `LoopInterrupted` | 125 |
| `MacCurrent` | macOS, Exec finishes | violation of `ExecFinishes` | 181 |
| `WinNoProfiler` | Windows, preemption, `os.Exit` and `ExitProcess` from C | no violation | 201 |
| `WinProfilerGoExit` | Windows, profiler and `os.Exit` | violation of `ExitNeverHangs` | 458 |
| `NoteFutex` | note, Linux | no violation | 140 |
| `NotePthread` | note, macOS | no violation | 176 |
| `NoteEvent` | note, Windows | no violation | 176 |
| `NoteFutexSema` | semaphore on futex, with timeout | no violation | 176 |
| `MutexCounter` | mutex, 3 threads, Linux and macOS | no violation | 28,847 |
| `MutexEvent` | mutex, 3 threads, Windows | no violation | 28,847 |
| `MutexSchedLock` | mutex, 3 threads, `sched.lock` | no violation | 32,075 |
| `MutexTwoRounds` | mutex, 3 threads, 2 rounds each | no violation | 14,111,659 |
| `NetEpoll` | netpoll, 3 threads, 2 Ps, epoll | no violation | 578,761 |
| `NetKqueue` | netpoll, kqueue | no violation | 698,614 |
| `NetIocp` | netpoll, IOCP | no violation | 968,139 |
| `NetNoNetwork` | netpoll, epoll, timers only | no violation | 468,103 |
| **OS boundary: with a fix** | | | |
| `CgoFixedPending` | cgo, fix in `sigtrampgo` only | no violation | 90 |
| `CgoFixedLoop` | cgo, fix in `sigtrampgo` only | no violation | 90 |
| `MacFixed` | macOS, atomic swap in `mexit` | no violation | 24,675 |
| `WinProfilerLockGoExit` | Windows, profiler with `suspendLock`, `os.Exit` | no violation | 1,173 |
| `WinProfilerLockCExit` | Windows, profiler with `suspendLock`, C calls `ExitProcess` | violation of `ExitNeverHangs` | 180 |
| **OS boundary: calibration and made-up defects** | | | |
| `NoteCalibrate` | `199c5979`, semasleep with timeout | violation of `NoLeftover` | 44 |
| `NoteNoConsume` | timeout expires and the wakeup is left over | violation of `NoLeftover` | 80 |
| `MacNoAdjustment` | macOS without the adjustment in `mexit` | violation of `ExecFinishes` | 159 |
| `WinNoGscan` | Windows, preemptM without `_Gscan` | violation of `ExitNeverHangs` | 94 |
| `MutexNoRetire` | thread sleeps without giving up the spinner role | deadlock | 2,229 |
| `MutexNoHint` | lock without `mutexSleeping` | deadlock | 2,686 |
| `NetNoNeedspinning` | without `needspinning` | violation of `TimerNotForgotten` | 531,088 |
| `NetNoTimerRecheck` | does not recheck the timers | violation of `TimerNotForgotten` | 580,063 |
| `NetKqueueNoRewake` | kqueue without passing the event on | violation of `TimerNotForgotten` | 698,614 |
| `NetIocpNoRewake` | IOCP without passing the packet on | violation of `TimerNotForgotten` | 698,614 |
| `NetDelayedWrite` | delayed timer write | violation of `TimerNotForgotten` | 877,014 |
| **Extra question** | | | |
| `QuestionEmptyBlock` | can flush publish an empty block? | violation of `NoEmptyBlock` | 4,092 |

"States" are distinct states visited. With an invariant violation or a deadlock, TLC stops at the
first one, so that count can change with the number of workers. Full TLC output is in [`output/`](output/).

## Running

Needs Java 11 or later. The script downloads TLC on first use.

    ./run.sh scheduler Scheduler CalibrateSTW
    ./run.sh cleanup   Cleanup   CurrentThreePs
    ./run.sh suspendg  SuspendG  SuspCurrent
    ./run.sh linux-cgo ExtraM    CgoCurrentLoop
    ./run.sh netpoll   Netpoll   NetEpoll

The saved outputs used one worker per run (`TLC_WORKERS=1`).

## 1. `scheduler/Scheduler.tla`: stopping the world and safe points

**What it describes.** Threads (M) enter and leave syscalls carrying a logical processor (P).
Meanwhile, someone stops the world or asks every P to run a function at a safe point, and sysmon
takes Ps away from threads that stay too long in a syscall.

| In the model | In the code |
|---|---|
| `S1` to `S9` | [`stopTheWorldWithSema`, proc.go 1651-1817](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L1651-L1817) |
| the `s5` loop | [retaking Ps in syscalls, 1736-1764](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L1736-L1764) |
| `F1` to `F9` | [`forEachPInternal`, 2218-2317](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L2218-L2317) |
| `MEnt2`, `MEnt3` | [`reentersyscall`: reads `gcwaiting` and only then changes the status, 4820-4837](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L4820-L4837) |
| `MEx1` to `MEx4` | [`exitsyscall`, 5021](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L5021) and [`exitsyscallTryGetP`, 5171](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L5171) |
| `ReadsSyscall`, `CASok`, `Recheck` | [`setBlockOnExitSyscall`, 6912-6956](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L6912-L6956) |
| `MIdle` | [`findRunnable` giving the P back, 3707-3734](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3707-L3734) |
| `MStop1`, `MStop2`, `Handoff` | [`gcstopm`, 3400](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3400) and [`handoffp`, 3235](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3235) |
| `YRead` to `YHandoff` | [`retake`, 6792](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L6792) |

**What it checks.** `WorldStopped` and `FnRan` are the `throw`s the runtime itself does
([1780-1802](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L1780-L1802), [2304-2311](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L2304-L2311)). `Links` says that M and P
point to each other. `STWFinishes` and `ForEachPFinishes` say that the operation finishes even if a
syscall never returns.

**Calibration.** [`e2f51fb9`](https://github.com/golang/go/commit/e2f51fb91713434620ecb94eb11ab0552f3a70f0)
(issue [81759](https://go.dev/issue/81759)). TLC's counterexample: the thread reads
`gcwaiting = false`; the STW sets `gcwaiting`, looks for Ps in syscalls and does not see this thread;
only then does the thread enter the syscall. The STW waits forever. This is the sequence described
in the commit. The commit also says that `forEachP` had the same problem, but that a regression test
would be hard because sysmon ends up hiding the failure. The model confirms both parts: without
relying on sysmon it hangs; relying on it, it finishes.

Two made-up defects test other parts: giving the P back without looking at `runSafePointFn`, and
taking the P without rechecking that the thread still owns it. Both are found.

**A false alarm.** With 2 Ps, TLC once flagged the current code. The mistake was in the model: sysmon
could give the same P back forever because it was "still too early", while the code limits that to
10ms per P ([6865](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L6865)). The assumption was corrected.

## 2. `cleanup/Cleanup.tla`: from the GC sweep to the cleanups

**What it describes.** The sweep finds objects with `runtime.AddCleanup` and puts their cleanups in
blocks, one per P. The last sweeper merges the partial blocks. `GOMAXPROCS` can change midway.

| In the model | In the code |
|---|---|
| `Begin`, `End`, `Drain` | [`activeSweep`, mgcsweep.go 159-215](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mgcsweep.go#L159-L215) |
| `Enqueue` | [`enqueueOn`, mcleanup.go 476-503](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mcleanup.go#L476-L503) |
| `Flush`, `FlushEnd` | [`flush`, 546-599](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mcleanup.go#L546-L599) and [`take`, 349](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mcleanup.go#L349) |
| `NewCycle`, `EndMarkTerm` | [mgc.go 1521](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mgc.go#L1521), [1619](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mgc.go#L1619) and [`gcSweep`, 2102](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mgc.go#L2102) |
| `Shrink` | [`procresize`, proc.go 6192](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L6192) and [`destroy`, 6168-6177](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L6168-L6177) |

**What it checks.** No block stranded on a disabled P; no partial block forgotten after the flush;
`workUnits` equal to the queue length; the cleanup counts add up; every queued cleanup eventually
runs.

**Calibration.** [`3cea2efd`](https://github.com/golang/go/commit/3cea2efd966cc583755e902b07d93908e7b8768a)
(issue [83361](https://go.dev/issue/83361)). TLC finds it: P2 queues a cleanup, the GC releases
`gcsema` before the sweep ends, `GOMAXPROCS` drops to 1, and P2's block is lost.

**A curiosity in the current code.** Can `flush` publish an empty block? TLC says yes. When a block's
contents exactly fill the space left in another, [line 579](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/mcleanup.go#L576-L590) keeps the now
empty block and line 587 publishes it. The effect is one extra unit of work, which wakes a goroutine
for nothing. It is not a correctness bug: the code does not promise otherwise. This comes from the
model and from reading the code; it was not reproduced in a Go program.

## 3. `suspendg/SuspendG.tla`: the GC pausing a goroutine

**What it describes.** To scan the stack of a goroutine in a loop without calls, the GC sends signals
to its thread, with a minimum interval between them. The goroutine may switch threads midway.

| In the model | In the code |
|---|---|
| `Look`, `Request` | [`suspendG`, preempt.go 206-288](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/preempt.go#L206-L288) |
| `Signal` | [`preemptM`, signal_unix.go 373-401](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/signal_unix.go#L373-L401) |
| `Handle` | [`doSigPreempt`, 342-359](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/signal_unix.go#L342-L359) |

**What it checks.** `suspendG` only returns the goroutine once it is stopped, and always manages to
stop it.

**Calibration.** [`d4fc38b7`](https://github.com/golang/go/commit/d4fc38b7b65e25099256c2bdef32dc55e25a2a16).
Counterexample: the goroutine switches threads, the new attempt falls within the minimum interval and
no signal is sent, but the code records it as if it had been. The deadline passes and nothing else
happens.

## 4. `linux-cgo/ExtraM.tla`: a thread created by C that calls Go

**The problem.** When returning to C, the thread marks itself as "in C"
([`isExtraInC = true`, cgocall.go 399](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/cgocall.go#L399)) before entering the syscall state. A
preemption signal that arrives in that window is dropped in
[signal_unix.go 448-470](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/signal_unix.go#L448-L470) without clearing `signalPending`. Since
[`preemptM`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/signal_unix.go#L373-L401) only sends a signal when `signalPending` is 0, that thread
never gets another one. The next time it runs a loop without calls, nothing interrupts it. There is a
similar window on entry to Go, before [line 381](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/cgocall.go#L381).

**What the model does not cover.** There is a second path to the same hang, and it is outside this
model. If the signal reaches a C thread after `dropm` has cleared its `g`, there is no M to update,
and `needm` can later hand that M, with `signalPending` still 1, to another thread. The model has a
single C thread that keeps its M, and has neither `dropm` nor `needm`. `CgoFixedPending` and
`CgoFixedLoop` therefore check only the change in `sigtrampgo`, not the one in `needm`. This path was
found by reading the code and confirmed with a program.

**Reproducing.** On linux/amd64 with a C compiler. `repro/` shows the first path (its loop lasts 1.5s
by construction) and `repro-thread-reuse/` the second (a watchdog stops the program).

    (cd linux-cgo/repro && go build -o /tmp/repro . && /tmp/repro 20000 15)
    (cd linux-cgo/repro-thread-reuse && go build -o /tmp/reuse . && /tmp/reuse)

With Go 1.27.5, `repro` hung in 2 of 2 runs of this version and `repro-thread-reuse` in 1 of 1.

[`fix-with-test.patch`](linux-cgo/fix-with-test.patch) is a proposed fix for both paths, with a
regression test for the first. It has not been reviewed by the Go team.

## 5. `macos/ExecMac.tla`: preemption, thread exit and `syscall.Exec`

**The problem.** On macOS, `Exec` waits for `pendingPreemptSignals` to reach zero
([proc.go 5390-5399](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L5390-L5399)). [`preemptM`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/signal_unix.go#L373-L401) adds 1 and
sends the signal after it has already released the goroutine. In the meantime the target thread can
exit and go past the [check in `mexit`, 2151-2157](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L2151-L2157). The signal goes to a dead
thread, nobody subtracts, and `Exec` waits forever. It takes a goroutine that ends while locked to its
thread (`LockOSThread`) and then an `Exec`: it is rare.

**Checking it.** No Mac was available. The same counter was enabled on Linux
([`linux-simulation.patch`](macos/linux-simulation.patch)). Without a delay, 2 of 2 runs finished.
With a 100 µs delay in the window, 2 of 2 hung. With an atomic swap in `mexit` and the same delay
([`linux-simulation-fixed.patch`](macos/linux-simulation-fixed.patch)), 2 of 2 finished. This shows
that the sequence exists in the code, not how often it happens on a Mac.

## 6. `windows/SuspendExit.tla`: `SuspendThread` and process exit

**What it describes.** On Windows, preemption suspends the thread
([`preemptM`, os_windows.go 1301](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/os_windows.go#L1301)). If the suspended thread is the one ending
the process, the process never ends. That is why [`exit`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/os_windows.go#L558-L563) takes
`suspendLock`.

**Result.** Preemption is correct in the model. The CPU profiler suspends threads
([1211](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/os_windows.go#L1211)) without `suspendLock`, and TLC reports the hang: this is issue 83609.
**The model adds a case:** putting the lock in the profiler fixes `os.Exit`, but not C code that calls
`ExitProcess` directly, because C does not go through `suspendLock`.

## 7. `note/Note.tla`: putting a thread to sleep and waking it

**What it describes.** A reused `note`, with and without a timeout, like sysmon's, on top of futex
([lock_futex.go 26-110](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/lock_futex.go#L26-L110)), pthread
([lock_sema.go 23-150](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/lock_sema.go#L23-L150), [os_darwin.go 41-89](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/os_darwin.go#L41-L89)) and the
Windows event ([os_windows.go 671-740](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/os_windows.go#L671-L740)). The system can wake the thread for
no reason, and the timeout can expire together with the wakeup.

**Calibration.** [`199c5979`](https://github.com/golang/go/commit/199c5979a482eb58ce6dc9a155dfabde18d129d0):
in the old futex `semasleep`, the timeout expired and the semaphore was left owing 1. TLC finds it.

## 8. `mutex/Mutex.tla`: the internal lock

**What it describes.** [`lock2`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/lock_spinbit.go#L165), [`unlock2`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/lock_spinbit.go#L277) and
[`unlock2Wake`](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/lock_spinbit.go#L347), with the stack of sleeping threads.

**The question.** Linux and macOS count wakeups; the Windows event stores at most one. Does the
runtime depend on there never being two? The `OneWakeup` invariant says there never are, so the
difference does not matter here. "Deadlock" in the table is a thread asleep with nobody to wake it.

## 9. `netpoll/Netpoll.tla`: the thread that waits for network and timers

**What it describes.** One thread sleeps in the kernel until the next timer; another creates a
shorter timer.

| In the model | In the code |
|---|---|
| `F0` to `F12` | [`findRunnable`, proc.go 3529-3910](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3529-L3910) |
| `N0`, `N1` | [`wakeNetPoller`, 4118](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L4118) |
| `K1`, `K2` | [`wakep`, 3316](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3316) |
| `B1`, `B2`, `E0` to `E3` | [epoll](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/netpoll_epoll.go#L81), [kqueue](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/netpoll_kqueue.go#L73), [IOCP](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/netpoll_windows.go#L130) |

**What it checks.** An expired timer is never stuck forever while some P is idle, without relying on
sysmon or on running goroutines giving up their P.

**Another false alarm.** The first version of the model flagged the current code. The thread creating
the timer finds no idle P and gives up; right after that, the last thread without work releases its P
and sleeps with no deadline. What the model lacked was [`needspinning`, 3724](https://github.com/golang/go/blob/371ba8d4f3f1af045923d00f53984f48568b7818/src/runtime/proc.go#L3724), which
exists for exactly this case. With it, the model passes; without it (`NetNoNeedspinning`), TLC finds
the problem again.

**Memory.** `NetDelayedWrite` leaves the timer write in the store buffer while the thread moves on.
The timer is forgotten. So the protocol depends on the total order that Go's atomics guarantee; the
model does not examine whether each architecture implements it correctly.

## What was left out

- **Weak memory.** Every access is treated as sequentially consistent, except in the netpoll test above.
- **Operating systems.** Kernel behavior is the documented one, as described in the models. Only Linux was actually exercised.
- **OS boundary:** network operations themselves, console and external signals, Windows high-resolution timers, failing system calls, returning memory to the system.
- **Time.** A delay becomes "can take any amount of time". The models see hangs, not slowness.
- **`scheduler/`:** goroutine queues, work stealing, netpoll, timers, cgo, `LockOSThread`, `freezetheworld`. Each thread has its own goroutine. `preemptall` is a single step.
- **GC:** marking, the write barrier, span contents, cleanup goroutines going to sleep and waking up.
- **`suspendg/`:** the goroutine leaves its thread on its own at most 3 times. Without this limit, TLC shows one that switches forever at the worst moment, a race the code accepts.
- **`linux-cgo/`:** `dropm` and `needm`, as explained in section 4.
- **Liveness assumptions.** The runtime makes progress, signals arrive and some land on a safe point. The models do not assume that a syscall returns, nor that sysmon helps, except in `CalibrateForEachPSysmon`.

## License

[MIT](LICENSE). The `.patch` files contain excerpts of the Go source, which is under the
[Go project's BSD-style license](https://github.com/golang/go/blob/master/LICENSE).
