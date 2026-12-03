class FirstException <: Exception {}
class SecondException <: Exception {}

main(): Int64 {
    var cleaned = 0
    let result: Int64 = try { 7 } finally { cleaned = cleaned + 1; 99 }
    let second = SecondException()
    var replaced = false
    try {
        try { throw FirstException() } finally { cleaned = cleaned + 1; throw second }
    } catch (e: SecondException) {
        replaced = refEq(e, second)
    }
    var valueReplaced = false
    try {
        let unused: Int64 = try { 5 } finally { throw second }
        println(unused)
    } catch (e: SecondException) {
        valueReplaced = refEq(e, second)
    }
    let ok = result == 7 && cleaned == 2 && replaced && valueReplaced
    println(ok)
    if (ok) { 0 } else { 1 }
}
