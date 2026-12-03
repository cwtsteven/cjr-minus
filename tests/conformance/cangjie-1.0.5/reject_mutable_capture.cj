main(): Int64 {
    var local = 1
    let f = spawn { local }
    f.get()
}
