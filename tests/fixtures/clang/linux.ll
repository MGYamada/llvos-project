; Clang 23.1.7 --target=aarch64-unknown-linux-gnu -O2 -S -emit-llvm twice.c.
target triple = "aarch64-unknown-linux-gnu"
define dso_local noundef range(i64 0, -1) i64 @twice(i64 noundef %0) local_unnamed_addr #0 {
  %2 = shl i64 %0, 1
  ret i64 %2
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "frame-pointer"="non-leaf-no-reserve" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="generic" "target-features"="+fp-armv8,+neon,+v8a,-fmv" }
