import Test262IntlPluralDataRows
import Test262IntlPluralDataRange
import Test262Reflexivity

/-!
Conditional on matching locale data in the two explicitly separate profiles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralData
open Values Objects


open Intl.PluralData (locales)
open IntlRangeErrors (Setup)

def verify : Bool → Program → Bool
  | false, .rows rs => decide (rs.map Row.locale = locales) && rs.all Row.verify
  | true, .range x y => x.verify && y.verify
  | _, _ => false

def Passed : Bool → Program → Prop
  | false, .rows rs => rs.map Row.locale = locales ∧ ∀ r ∈ rs, Compared r
  | true, .range x y => Setup.us.Prepared ∧ Observed x ∧ Observed y
  | _, _ => False

theorem verified {b p} (ok : verify b p = true) : Passed b p := by
  cases b <;> cases p
  · rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,fun _ hit => compared ((checked_all _ _).mp ok.2 _ hit)⟩
  · cases ok
  · cases ok
  · rw [verify,Bool.and_eq_true] at ok
    exact ⟨Setup.us.prepared,observed ok.1,observed ok.2⟩


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlPluralData
