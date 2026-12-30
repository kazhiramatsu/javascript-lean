import Test262IntlPluralExactCheck
import Test262Reflexivity

/-!
Bind the two Script modes to the entire source and the typed category checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralExact
open Values Objects



def selected (difference : Bool) : Program → Bool
  | .special => !difference
  | .compare _ _ => difference

def certify (difference : Bool) (p : Program) := selected difference p && verify p

def Pass (difference : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    selected difference p = true ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {difference : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : certify difference p = true) (mode : Bool) : Pass difference mode (script mode src) := by
  rw [certify,Bool.and_eq_true] at yes
  exact ⟨_,_,lexedWith lexAll bind comment lex mode,read,yes.1,verified yes.2⟩
end JsProof.Test262.IntlPluralExact
