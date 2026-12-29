import Test262TypedIndexFacts

/-! Typed index coverage for 64 to 95. Each expensive canonical
key check is reduced separately before combining the results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedIndices.Scalar

private theorem key64 : checkedKey 64 = true := by decide +kernel
private theorem key65 : checkedKey 65 = true := by decide +kernel
private theorem key66 : checkedKey 66 = true := by decide +kernel
private theorem key67 : checkedKey 67 = true := by decide +kernel
private theorem key68 : checkedKey 68 = true := by decide +kernel
private theorem key69 : checkedKey 69 = true := by decide +kernel
private theorem key70 : checkedKey 70 = true := by decide +kernel
private theorem key71 : checkedKey 71 = true := by decide +kernel
private theorem key72 : checkedKey 72 = true := by decide +kernel
private theorem key73 : checkedKey 73 = true := by decide +kernel
private theorem key74 : checkedKey 74 = true := by decide +kernel
private theorem key75 : checkedKey 75 = true := by decide +kernel
private theorem key76 : checkedKey 76 = true := by decide +kernel
private theorem key77 : checkedKey 77 = true := by decide +kernel
private theorem key78 : checkedKey 78 = true := by decide +kernel
private theorem key79 : checkedKey 79 = true := by decide +kernel

theorem block4 : table 64 16 = true := by
  have h0 : table 64 0 = true := rfl
  have h1 := step h0 key64
  have h2 := step h1 key65
  have h3 := step h2 key66
  have h4 := step h3 key67
  have h5 := step h4 key68
  have h6 := step h5 key69
  have h7 := step h6 key70
  have h8 := step h7 key71
  have h9 := step h8 key72
  have h10 := step h9 key73
  have h11 := step h10 key74
  have h12 := step h11 key75
  have h13 := step h12 key76
  have h14 := step h13 key77
  have h15 := step h14 key78
  exact step h15 key79

private theorem key80 : checkedKey 80 = true := by decide +kernel
private theorem key81 : checkedKey 81 = true := by decide +kernel
private theorem key82 : checkedKey 82 = true := by decide +kernel
private theorem key83 : checkedKey 83 = true := by decide +kernel
private theorem key84 : checkedKey 84 = true := by decide +kernel
private theorem key85 : checkedKey 85 = true := by decide +kernel
private theorem key86 : checkedKey 86 = true := by decide +kernel
private theorem key87 : checkedKey 87 = true := by decide +kernel
private theorem key88 : checkedKey 88 = true := by decide +kernel
private theorem key89 : checkedKey 89 = true := by decide +kernel
private theorem key90 : checkedKey 90 = true := by decide +kernel
private theorem key91 : checkedKey 91 = true := by decide +kernel
private theorem key92 : checkedKey 92 = true := by decide +kernel
private theorem key93 : checkedKey 93 = true := by decide +kernel
private theorem key94 : checkedKey 94 = true := by decide +kernel
private theorem key95 : checkedKey 95 = true := by decide +kernel

theorem block5 : table 80 16 = true := by
  have h0 : table 80 0 = true := rfl
  have h1 := step h0 key80
  have h2 := step h1 key81
  have h3 := step h2 key82
  have h4 := step h3 key83
  have h5 := step h4 key84
  have h6 := step h5 key85
  have h7 := step h6 key86
  have h8 := step h7 key87
  have h9 := step h8 key88
  have h10 := step h9 key89
  have h11 := step h10 key90
  have h12 := step h11 key91
  have h13 := step h12 key92
  have h14 := step h13 key93
  have h15 := step h14 key94
  exact step h15 key95

end JsProof.Test262.TypedIndices.Scalar
