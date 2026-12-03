open class ParentException <: Exception {}
class ChildException <: ParentException {}
class OtherException <: Exception {}

main(): Int64 {
    let original = ChildException()
    var seen = 0
    try {
        throw original
    } catch (_: OtherException) {
        seen = -100
    } catch (e: ParentException) {
        if (refEq(e, original)) { seen = seen + 1 }
    } catch (_) {
        seen = -200
    }
    try {
        throw OtherException()
    } catch (_: ChildException | OtherException) {
        seen = seen + 10
    }
    try {
        throw ChildException()
    } catch (_) {
        seen = seen + 100
    }
    println(seen)
    if (seen == 111) { 0 } else { 1 }
}
