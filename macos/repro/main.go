// Goroutines locked to a thread (LockOSThread) end while the GC sends
// preemption signals; the thread ends with them. Then the program calls
// syscall.Exec. On macOS, Exec waits for pendingPreemptSignals to reach zero.
//
// This version re-executes /proc/self/exe, so it is for the Linux simulation.
package main

import (
	"fmt"
	"os"
	"runtime"
	"sync"
	"syscall"
	"time"
)

func main() {
	if len(os.Args) > 1 && os.Args[1] == "end" {
		fmt.Println("exec worked")
		return
	}
	end := time.Now().Add(8 * time.Second)
	var wg sync.WaitGroup
	for i := 0; i < 4*runtime.GOMAXPROCS(0); i++ {
		wg.Go(func() {
			for time.Now().Before(end) {
				c := make(chan int)
				go func() {
					runtime.LockOSThread() // ends without unlocking: the thread dies
					x := 0
					for i := 0; i < 20000; i++ {
						x += i
					}
					c <- x
				}()
				<-c
			}
		})
	}
	wg.Go(func() {
		var ms runtime.MemStats
		for time.Now().Before(end) {
			runtime.ReadMemStats(&ms)
		}
	})
	wg.Wait()
	time.Sleep(200 * time.Millisecond)
	fmt.Println("calling exec")
	err := syscall.Exec("/proc/self/exe", []string{"repro", "end"}, os.Environ())
	fmt.Println(err)
}
