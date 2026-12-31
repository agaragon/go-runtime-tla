// The same lost signal, outliving the thread: each callback runs on a new C
// thread, and the M of a thread that ended is reused with signalPending still 1.
package main

/*
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>
#include <unistd.h>

static long nstops;
static void setStops(long n) { __atomic_store_n(&nstops, n, __ATOMIC_SEQ_CST); }
static void* watch(void* a) { long last = -1; for (;;) { sleep(2); long n = __atomic_load_n(&nstops, __ATOMIC_SEQ_CST); if (n == last) { printf("HUNG after %ld stops\n", n); fflush(stdout); _exit(3); } last = n; } }

extern void goNop();
extern void goSpin();

static void* nopThread(void* a) { goNop(); return NULL; }
static void* spinThread(void* a) { goSpin(); return NULL; }

static void* thread(void* arg) {
	for (;;) {
		for (int i = 0; i < 1000; i++) { pthread_t n; pthread_create(&n, NULL, nopThread, NULL); pthread_join(n, NULL); }
		pthread_t s; pthread_create(&s, NULL, spinThread, NULL); pthread_join(s, NULL);
	}
	return NULL;
}

static void start() {
	pthread_t t;
	pthread_create(&t, NULL, thread, NULL);
	pthread_t w;
	pthread_create(&w, NULL, watch, NULL);
}
*/
import "C"

import (
	"fmt"
	"runtime"
	"sync/atomic"
)

var stops atomic.Uint64

//export goNop
func goNop() {}

// goSpin loops until the world has been stopped twice more.
// The loop has no calls, so only a signal can preempt it.
//
//export goSpin
func goSpin() {
	n := stops.Load() + 2
	for stops.Load() < n {
	}
}

func main() {
	C.start()
	var ms runtime.MemStats
	for range 1500000 {
		runtime.ReadMemStats(&ms) // stops the world
		C.setStops(C.long(stops.Add(1)))
	}
	fmt.Println("OK")
}
