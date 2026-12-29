import Test262MathApproxRead

/-!
Implementation-comparison evidence only. The theorem establishes a conditional verdict for the entire original Script, including a reference execution and a counterexample under an adjacent-result policy. It does not prove universal conformance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathApprox
open JsProof.Values JsProof.Objects

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Encodes.negative (ok : Encodes x n) :
    x.negate.finiteUnits = some (true,n*Decimal.scale) := by
  cases x with
  | nan => cases ok
  | signed s m =>
    rw [Encodes,Number.finiteUnits] at ok
    split at ok
    next finite =>
      obtain ⟨rfl,mag⟩ := Prod.mk.inj (Option.some.inj ok)
      rw [Number.negate,Number.finiteUnits,ite_eq_left finite,mag]
      rfl
    next => cases ok

theorem Ideal.power_input (ok : Ideal (.reciprocal b n) y) :
    (Number.ofNat n).negate.finiteUnits = some (true,n*Decimal.scale) ∧
    Decimal.Rounded false 1 (b^n) y := by
  cases ok with
  | reciprocal _ _ exp rounded => exact ⟨Encodes.negative exp,rounded⟩

theorem Pass.conditional (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Executes reference p ∧ ¬ Executes nearby p ∧
      (∀ f, Executes f p ↔ Agrees p f) := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run.ideal,run.adjacentFailure.not_executed,run.exactBoundary⟩

end JsProof.Test262.MathApprox
