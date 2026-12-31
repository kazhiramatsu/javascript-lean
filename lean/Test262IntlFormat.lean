import Test262IntlFormatRun
import Test262Source

/-!
Tie the immutable statement sequence, typed input table and mode to
the complete source. Quantify over every fixed implementation of the
locale data, decimal spelling and numeric formatting operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open Objects.Intl.Format (Data)

def verify (m : Mode) (p : Program) :=
  decide (p.mode = m) && decide (0 < p.locales.length ∧ 0 < p.choices.length) &&
  decide (0 < p.literals.length ∧ p.literals.length ≤ 64) && p.literals.all (valid m)

structure Passed (m : Mode) (p : Program) : Prop where
  mode : p.mode = m
  typed : ∀ x ∈ p.literals, Denotes x x.input ∧ Admits m x.input
  nonempty : 0 < p.comparisons
  run : ∀ d : Data, Outer d m p.choices p.inputs p.locales p.comparisons

theorem verified {m p} (yes : verify m p = true) : Passed m p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,Values.checked_all] at yes
  obtain ⟨⟨⟨same,h,w⟩,pos,small⟩,kinds⟩ := yes
  refine ⟨same,fun x hx => ⟨denotes x,typed (kinds x hx)⟩,
    Nat.mul_pos (Nat.mul_pos h w) pos,fun d => ?_⟩
  have length : p.inputs.length = p.literals.length := List.length_map _
  have run := outside d m (xs:=p.inputs) (by rw [length];exact small) p.choices p.locales
  rw [length] at run
  exact run


def Pass (profile : Mode) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed profile p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {profile : Mode}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlFormat
