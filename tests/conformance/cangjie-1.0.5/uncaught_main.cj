main(): Int64 {
    try { throw Exception("probe-main-failure") } finally { println("main-cleanup") }
}
