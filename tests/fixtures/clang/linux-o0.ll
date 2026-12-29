; Clang 23.1.7 -O0 -S -emit-llvm twice.c, reduced to the function and its attributes.
target triple = "aarch64-unknown-linux-gnu"
define dso_local i64 @twice(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  store i64 %0, ptr %2, align 8
  %3 = load i64, ptr %2, align 8
  %4 = load i64, ptr %2, align 8
  %5 = add i64 %3, %4
  ret i64 %5
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="non-leaf-no-reserve" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="generic" "target-features"="+fp-armv8,+neon,+v8a,-fmv" }
