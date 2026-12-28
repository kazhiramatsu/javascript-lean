import Test262RegExpBehindObserve

/-! Complete Scripts with optional global initialization. Each
subsequent row observes the state left by its predecessor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Objects

structure Program where
  seed : Init
  rows : List Row
  deriving Lean.ToExpr

def run (p : Program) := do
  let (v,h) ← setup p.seed
  execute v h p.rows

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ v h t, Bound p.seed v h ∧ Ran v h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨v,h⟩,init,rows⟩ := Assign.bind_some_iff.mp hit
    exact ⟨v,h,t,bound init,executed rows⟩

end JsProof.Test262.RegExpBehind
