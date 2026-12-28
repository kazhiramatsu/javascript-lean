import Test262RegExpReplacementValue

/-! A successful diagnostic contains a witness that the alternate
renderer reaches an unequal comparison from the same original state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplacementRendering

inductive Program where
  | asSearch (first : Row) (rest : List Row)
  | asValue (arg : Job)
  deriving Lean.ToExpr

def check : Program → Bool
  | .asSearch r rs => (contrast r rs).isSome
  | .asValue p => (distinguish p).isSome

def Verified : Program → Prop
  | .asSearch r rs => ∃ m, Contrast r rs m
  | .asValue p => ∃ other, Distinguished p other

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | asSearch r rs =>
    rw [check] at ok
    cases hit : contrast r rs with
    | none => rw [hit] at ok;cases ok
    | some m => exact ⟨m,contrasted hit⟩
  | asValue p =>
    rw [check] at ok
    cases hit : distinguish p with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨t,distinguished hit⟩

end JsProof.Test262.RegExpReplacementRendering
