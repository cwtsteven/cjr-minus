main(): Int64 {
    let box = Box<Int64>(0)
    let f = spawn { box.value = 42; box }
    let first = f.get()
    let second = f.get()
    let nested = spawn { let child = spawn { 9 }; child.get() }
    let ok = refEq(first, box) && refEq(second, first) && first.value == 42 && nested.get() == 9
    println(ok)
    if (ok) { 0 } else { 1 }
}
