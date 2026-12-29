import Test262TypedIndexFacts

/-! Larger finite index certificates for dense methods. Each block certifies
the UTF-16 key, canonical numeric route, exact binary64 index and its sign. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedIndices.Scalar

open Values Objects

private theorem key32 : checkedKey 32 = true := by decide +kernel
private theorem key33 : checkedKey 33 = true := by decide +kernel
private theorem key34 : checkedKey 34 = true := by decide +kernel
private theorem key35 : checkedKey 35 = true := by decide +kernel
private theorem key36 : checkedKey 36 = true := by decide +kernel
private theorem key37 : checkedKey 37 = true := by decide +kernel
private theorem key38 : checkedKey 38 = true := by decide +kernel
private theorem key39 : checkedKey 39 = true := by decide +kernel
private theorem key40 : checkedKey 40 = true := by decide +kernel
private theorem key41 : checkedKey 41 = true := by decide +kernel
private theorem key42 : checkedKey 42 = true := by decide +kernel
private theorem key43 : checkedKey 43 = true := by decide +kernel
private theorem key44 : checkedKey 44 = true := by decide +kernel
private theorem key45 : checkedKey 45 = true := by decide +kernel
private theorem key46 : checkedKey 46 = true := by decide +kernel
private theorem key47 : checkedKey 47 = true := by decide +kernel
private theorem key48 : checkedKey 48 = true := by decide +kernel
private theorem key49 : checkedKey 49 = true := by decide +kernel
private theorem key50 : checkedKey 50 = true := by decide +kernel
private theorem key51 : checkedKey 51 = true := by decide +kernel
private theorem key52 : checkedKey 52 = true := by decide +kernel
private theorem key53 : checkedKey 53 = true := by decide +kernel
private theorem key54 : checkedKey 54 = true := by decide +kernel
private theorem key55 : checkedKey 55 = true := by decide +kernel
private theorem key56 : checkedKey 56 = true := by decide +kernel
private theorem key57 : checkedKey 57 = true := by decide +kernel
private theorem key58 : checkedKey 58 = true := by decide +kernel
private theorem key59 : checkedKey 59 = true := by decide +kernel
private theorem key60 : checkedKey 60 = true := by decide +kernel
private theorem key61 : checkedKey 61 = true := by decide +kernel
private theorem key62 : checkedKey 62 = true := by decide +kernel
private theorem key63 : checkedKey 63 = true := by decide +kernel

theorem block2 : table 32 16 = true := by
  have h0 : table 32 0 = true := rfl
  have h1 := step h0 key32
  have h2 := step h1 key33
  have h3 := step h2 key34
  have h4 := step h3 key35
  have h5 := step h4 key36
  have h6 := step h5 key37
  have h7 := step h6 key38
  have h8 := step h7 key39
  have h9 := step h8 key40
  have h10 := step h9 key41
  have h11 := step h10 key42
  have h12 := step h11 key43
  have h13 := step h12 key44
  have h14 := step h13 key45
  have h15 := step h14 key46
  exact step h15 key47

theorem block3 : table 48 16 = true := by
  have h0 : table 48 0 = true := rfl
  have h1 := step h0 key48
  have h2 := step h1 key49
  have h3 := step h2 key50
  have h4 := step h3 key51
  have h5 := step h4 key52
  have h6 := step h5 key53
  have h7 := step h6 key54
  have h8 := step h7 key55
  have h9 := step h8 key56
  have h10 := step h9 key57
  have h11 := step h10 key58
  have h12 := step h11 key59
  have h13 := step h12 key60
  have h14 := step h13 key61
  have h15 := step h14 key62
  exact step h15 key63

end JsProof.Test262.TypedIndices.Scalar
