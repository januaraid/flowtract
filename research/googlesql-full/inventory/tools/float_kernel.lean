/-! What the kernel of Lean 4.36.0 computes for the core type `Float` (run: `lean float_kernel.lean`, exit 0).
The arithmetic, comparison and NaN of `Float` are definitions over `Float.Model`; `Float.sin`, `Float.exp`, `Float.log`
and the like are `opaque` and do not reduce. Six small statements, no statement about BigQuery. -/
theorem add_decide : ((0.1 : Float) + 0.2).toBits = 0x3FD3333333333334 := by decide
theorem add_rfl : ((0.1 : Float) + 0.2).toBits = 0x3FD3333333333334 := by rfl
theorem add_kernel : ((0.1 : Float) + 0.2).toBits = 0x3FD3333333333334 := by decide +kernel
theorem nan_kernel : ((0.0 : Float) / 0.0 == (0.0 : Float) / 0.0) = false := by decide +kernel
theorem zero_kernel : ((-0.0 : Float) == 0.0) = true := by decide +kernel
/-- The order of additions changes the sum. -/
theorem order_kernel : (((1e16 : Float) + 1.0) + (-1e16) == (1e16 : Float) + (-1e16) + 1.0) = false := by decide +kernel
#print axioms order_kernel
