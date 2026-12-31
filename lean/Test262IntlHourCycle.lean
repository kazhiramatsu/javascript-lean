import Test262IntlHourCycleOrder
import Test262IntlHourCycleRead
import Test262Source
import Test262Reflexivity

/-!
Keep the data-dependent first failure separate from all
ordinary script profiles. Prove the complete ordered loop for every
allowed combination of short and long cycles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

def verify (path p : Program) := decide (p = path)

def Claims : Program → Prop
  | .date => Styled false ∧ ∀ w host,
      Visit (.style false w) host operations ∧ quantity (.style false w) = 0
  | .time => Styled true ∧ ∀ w host,
      Visit (.style true w) host operations ∧ quantity (.style true w) = 14
  | .numeric => WithHour ∧ (∀ host, Visit .numeric host operations) ∧ quantity .numeric = 22
  | .helper => LocaleHelper
  | .locale => LocaleRows
  | .defaultData => UsesData

theorem verified (path : Program) : Claims path := by
  cases path with
  | date => exact ⟨style _,fun _ _ => ⟨visits _ _,rfl⟩⟩
  | time => exact ⟨style _,fun _ _ => ⟨visits _ _,rfl⟩⟩
  | numeric => exact ⟨withHour,visits _,rfl⟩
  | helper => exact helper
  | locale => exact rows
  | defaultData => exact uses

def Pass (path : Program) (strict : Bool) (effective : String) : Prop :=
  ∃ ts, LexedWith lexAll strict effective ts ∧ parse ts = some path ∧ Claims path

theorem passBoth {src header body : String} {ts : Tokens} {path p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify path p = true) (mode : Bool) : Pass path mode (script mode src) := by
  have eq : p = path := of_decide_eq_true yes
  rw [eq] at read
  exact ⟨_,lexedWith lexAll bind comment lex mode,read,verified path⟩

end JsProof.Test262.IntlHourCycle
