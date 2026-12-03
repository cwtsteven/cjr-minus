main(): Int64 {
    var local = 1
    func readLocal(): Int64 { local }
    let f = spawn { readLocal() }
    f.get()
}
