class FirstException <: Exception {}
class SecondException <: Exception {}

main(): Int64 {
    let second = SecondException()
    var seen = 0
    try {
        try {
            throw FirstException()
        } catch (_: FirstException) {
            seen = seen + 1
            throw second
        } catch (_: SecondException) {
            seen = -100
        } finally {
            seen = seen + 10
        }
    } catch (e: SecondException) {
        if (refEq(e, second)) { seen = seen + 100 }
    }
    println(seen)
    if (seen == 111) { 0 } else { 1 }
}
