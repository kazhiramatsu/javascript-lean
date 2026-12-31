import Test262IntlRelativeResultState
import Test262IntlRelativeResultRead
import Test262Reflexivity
import Test262Source

/-!
Assume the supported en-US defaults. The argument and the
expected assertions come from different positions in the Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeResult
open Values Objects


open Intl.Relative (Built refs build)
open IntlRelativeMatch (empty)

def verify (p : Program) :=
  accepts p.n && decide (p.first = fields initial ∧
    p.middle = fields (body p.n) ∧ p.last = fields (ending p.n))

structure Passed (p : Program) : Prop where
  receiver : Entered p.n
  assembled : Built (build empty (segments p.n)) 2 (refs 3 (segments p.n)) (segments p.n)
  claims : p.first = fields initial ∧
    p.middle = fields (body p.n) ∧ p.last = fields (ending p.n)
  checks : ∃ h t u,
    Inspected 3 initial (materialize initial (body p.n) (ending p.n)) h ∧
    Inspected 4 (body p.n) h t ∧ Inspected 5 (ending p.n) t u

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨entered ok.1,Intl.Relative.built empty _,ok.2,walked ..⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlRelativeResult
