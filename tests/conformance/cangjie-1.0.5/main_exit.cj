import std.sync.Mutex

main(): Int64 {
    let mutex = Mutex()
    mutex.lock()
    let pending = spawn {
        mutex.lock()
        println("unexpected-child-completion")
        mutex.unlock()
    }
    println("main-exit")
    0
}
