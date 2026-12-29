import Test262MathRoundRead

/-!
Whole script lexical evidence, parsed syntax and semantic execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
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

theorem Pass.results (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p ∧
      Compared p.special ∧ (∀ n, n ≤ p.bound → Compared (MathDual.tenth n)) ∧
      (∀ n : Nat, 6 ≤ n → n ≤ p.bound → Compared (MathDual.tenth (-(n:Int)))) := by
  obtain ⟨ts,p,spell,parsed,run⟩ := ok
  refine ⟨ts,p,spell,parsed,run,run.decreasing.initial,?_,?_⟩
  · intro n le
    exact regular (s:=false) (Nat.le_trans le run.upper) (by intro bad; cases bad) rfl
  · intro n lo hi
    have bound := Nat.le_trans hi run.upper
    apply regular (s:=true) bound (fun _ => Nat.le_trans (by decide) lo)
    apply Bool.eq_false_iff.mpr
    intro branch
    exact Nat.ne_of_gt lo ((selected_iff true bound).mp branch).2

end JsProof.Test262.MathRound
