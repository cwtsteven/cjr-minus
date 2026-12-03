import std.sync.*

class ChildException <: Exception {}

main(): Int64 {
    let mutex = Mutex()
    var innerReleasedOnce = false
    synchronized(mutex) {
        try {
            synchronized(mutex) { throw ChildException() }
        } catch (_) {}
        let contender = spawn {
            let acquired = mutex.tryLock()
            if (acquired) { mutex.unlock() }
            acquired
        }
        innerReleasedOnce = !contender.get()
    }
    let original = ChildException()
    let failed: Future<Int64> = spawn {
        synchronized(mutex) { throw original }
    }
    var sameException = false
    try { failed.get() } catch (e: ChildException) { sameException = refEq(e, original) }
    let contender = spawn {
        let acquired = mutex.tryLock()
        if (acquired) { mutex.unlock() }
        acquired
    }
    let released = contender.get()
    var illegal = false
    try { mutex.unlock() } catch (_: IllegalSynchronizationStateException) { illegal = true }
    let ok = innerReleasedOnce && sameException && released && illegal
    println(ok)
    if (ok) { 0 } else { 1 }
}
