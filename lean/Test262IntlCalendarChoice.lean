import Test262IntlCalendarChoiceRun
import Test262Reflexivity
import Test262Source

/-!
Bind the resolution plan to an unmodified source in both script
modes. In the two diagnostic lanes establish the host-data versus
algorithm distinction by one additional run with the same extra data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCalendarChoice
open Values (Text Number)
open Objects


open Intl.CalendarChoice
open Intl.Options (ascii)
def Alternative (p : Program) : Prop :=
  match p with
  | .fallback => Executes deployed true {} p.plan (.passed p.size)
  | .ignored => Executes deployed true {} p.plan p.observed
  | _ => True

theorem alternative (p : Program) : Alternative p := by
  cases p with
  | fallback => exact recoded
  | ignored => exact extraMatters
  | _ => exact True.intro

def Pass (path : Lane) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Passed path p ∧ Alternative p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {path : Lane}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify path p = true) (mode : Bool) : Pass path mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes,alternative p⟩

end JsProof.Test262.IntlCalendarChoice
