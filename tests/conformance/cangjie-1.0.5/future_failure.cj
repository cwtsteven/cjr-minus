class ChildException <: Exception {}

main(): Int64 {
    let original = ChildException()
    let f: Future<Int64> = spawn { throw original }
    var caught = 0
    try { f.get() } catch (e: ChildException) {
        if (refEq(e, original)) { caught = caught + 1 }
    }
    try { f.get() } catch (e: ChildException) {
        if (refEq(e, original)) { caught = caught + 1 }
    }
    println(caught)
    if (caught == 2) { 0 } else { 1 }
}
