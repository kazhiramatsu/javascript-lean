import Test262SyncEvalParamsArrow

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def parse (ts : Tokens) : Option Program :=
  Read.direct ts <|> Read.arrow ts

theorem parsed {ts : Tokens} {p : Program} (h : parse ts = some p) :
    Read.direct ts = some p ∨ (Read.direct ts = none ∧ Read.arrow ts = some p) := by
  unfold parse at h
  cases q : Read.direct ts with
  | none => rw [q] at h; exact .inr ⟨rfl,h⟩
  | some r => rw [q] at h; exact .inl h

end JsProof.Test262.SyncEvalParams
