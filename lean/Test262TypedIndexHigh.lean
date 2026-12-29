import Test262TypedIndexFacts

/-! Typed index coverage for 96 to 127. Each expensive canonical
key check is reduced separately before combining the results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedIndices.Scalar

private theorem key96 : checkedKey 96 = true := by decide +kernel
private theorem key97 : checkedKey 97 = true := by decide +kernel
private theorem key98 : checkedKey 98 = true := by decide +kernel
private theorem key99 : checkedKey 99 = true := by decide +kernel
private theorem key100 : checkedKey 100 = true := by decide +kernel
private theorem key101 : checkedKey 101 = true := by decide +kernel
private theorem key102 : checkedKey 102 = true := by decide +kernel
private theorem key103 : checkedKey 103 = true := by decide +kernel
private theorem key104 : checkedKey 104 = true := by decide +kernel
private theorem key105 : checkedKey 105 = true := by decide +kernel
private theorem key106 : checkedKey 106 = true := by decide +kernel
private theorem key107 : checkedKey 107 = true := by decide +kernel
private theorem key108 : checkedKey 108 = true := by decide +kernel
private theorem key109 : checkedKey 109 = true := by decide +kernel
private theorem key110 : checkedKey 110 = true := by decide +kernel
private theorem key111 : checkedKey 111 = true := by decide +kernel

theorem block6 : table 96 16 = true := by
  have h0 : table 96 0 = true := rfl
  have h1 := step h0 key96
  have h2 := step h1 key97
  have h3 := step h2 key98
  have h4 := step h3 key99
  have h5 := step h4 key100
  have h6 := step h5 key101
  have h7 := step h6 key102
  have h8 := step h7 key103
  have h9 := step h8 key104
  have h10 := step h9 key105
  have h11 := step h10 key106
  have h12 := step h11 key107
  have h13 := step h12 key108
  have h14 := step h13 key109
  have h15 := step h14 key110
  exact step h15 key111

private theorem key112 : checkedKey 112 = true := by decide +kernel
private theorem key113 : checkedKey 113 = true := by decide +kernel
private theorem key114 : checkedKey 114 = true := by decide +kernel
private theorem key115 : checkedKey 115 = true := by decide +kernel
private theorem key116 : checkedKey 116 = true := by decide +kernel
private theorem key117 : checkedKey 117 = true := by decide +kernel
private theorem key118 : checkedKey 118 = true := by decide +kernel
private theorem key119 : checkedKey 119 = true := by decide +kernel
private theorem key120 : checkedKey 120 = true := by decide +kernel
private theorem key121 : checkedKey 121 = true := by decide +kernel
private theorem key122 : checkedKey 122 = true := by decide +kernel
private theorem key123 : checkedKey 123 = true := by decide +kernel
private theorem key124 : checkedKey 124 = true := by decide +kernel
private theorem key125 : checkedKey 125 = true := by decide +kernel
private theorem key126 : checkedKey 126 = true := by decide +kernel
private theorem key127 : checkedKey 127 = true := by decide +kernel

theorem block7 : table 112 16 = true := by
  have h0 : table 112 0 = true := rfl
  have h1 := step h0 key112
  have h2 := step h1 key113
  have h3 := step h2 key114
  have h4 := step h3 key115
  have h5 := step h4 key116
  have h6 := step h5 key117
  have h7 := step h6 key118
  have h8 := step h7 key119
  have h9 := step h8 key120
  have h10 := step h9 key121
  have h11 := step h10 key122
  have h12 := step h11 key123
  have h13 := step h12 key124
  have h14 := step h13 key125
  have h15 := step h14 key126
  exact step h15 key127

end JsProof.Test262.TypedIndices.Scalar
