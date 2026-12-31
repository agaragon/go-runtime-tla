// A thread created by C calls Go many times. Meanwhile, the program keeps
// stopping the world. If a preemption signal arrives while the thread is
// returning to C, m.signalPending stays 1 forever, and a loop without calls on
// that thread can no longer be interrupted.
package main

/*
#include <pthread.h>
#include <stdint.h>
#include <unistd.h>
extern void goNop(void);
extern void goSpin(void);
static int calls;
static void *watchdog(void *a) { usleep(1500*1000); __atomic_store_n((int32_t*)a, 1, __ATOMIC_SEQ_CST); return 0; }
static int32_t flag;
static int32_t *ptr(void) { return &flag; }
static void *work(void *a) {
	for (;;) {
		for (int i = 0; i < calls; i++) goNop();
		__atomic_store_n(&flag, 0, __ATOMIC_SEQ_CST);
		pthread_t w; pthread_create(&w, 0, watchdog, &flag);
		goSpin();
		pthread_join(w, 0);
	}
}
static void start(int n) { calls = n; pthread_t t; pthread_create(&t, 0, work, 0); }
*/
import "C"

import (
	"fmt"
	"os"
	"runtime"
	"strconv"
	"sync/atomic"
	"time"
	"unsafe"
)

var rounds atomic.Int32

//export goNop
func goNop() {}

//export goSpin
func goSpin() {
	p := (*int32)(unsafe.Pointer(C.ptr()))
	rounds.Add(1)
	for atomic.LoadInt32(p) == 0 { // no calls: only a signal can stop it
	}
}

func main() {
	if len(os.Args) != 3 {
		fmt.Println("usage: repro <calls per round> <seconds>")
		os.Exit(2)
	}
	n, _ := strconv.Atoi(os.Args[1])
	seconds, _ := strconv.Atoi(os.Args[2])
	fmt.Println(runtime.Version(), "calls per round:", n)
	C.start(C.int(n))
	// Stop the world repeatedly and time each stop. Without the bug, each stop
	// takes much less than 1s: the loop in goSpin is interrupted by a signal.
	var ms runtime.MemStats
	var worst time.Duration
	end := time.Now().Add(time.Duration(seconds) * time.Second)
	stops := 0
	for time.Now().Before(end) {
		t := time.Now()
		runtime.ReadMemStats(&ms)
		d := time.Since(t)
		stops++
		worst = max(worst, d)
		if d > time.Second {
			fmt.Printf("HUNG: at stop %d, stopping the world took %v\n", stops, d.Round(time.Millisecond))
			os.Exit(1)
		}
	}
	fmt.Printf("%d stops, the worst took %v, %d loop rounds\n", stops, worst.Round(time.Microsecond), rounds.Load())
	fmt.Println("did not hang")
}
