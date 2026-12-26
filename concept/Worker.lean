-- A runtime-free worker whose exported ABI is i64 (i64).
@[export square]
def square (x : UInt64) : UInt64 := x * x
