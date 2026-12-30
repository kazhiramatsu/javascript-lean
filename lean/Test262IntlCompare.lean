import Test262IntlCompareRead
import Test262IntlCompareLoop
import Test262IntlCompareMissing

/-!
Bind the explicit collation-data conditions to both complete source variants. Require a nonempty string table and exact grid pair coverage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


def verify : Program → Bool
  | .missing ss => check ss
  | .grid _ => decide (cells.length = 4)

def Passed (p : Program) := Constructed ∧
  match p with
  | .missing ss => Visits ss
  | .grid left => cells.length = 4 ∧ Iterated left

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨constructed,?_⟩
  cases p with
  | missing _ => exact visits ok
  | grid _ => exact ⟨of_decide_eq_true ok,iterated _⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCompare
