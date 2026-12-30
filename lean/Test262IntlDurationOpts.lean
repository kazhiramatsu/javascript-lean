import Test262IntlDurationOptsRead
import Test262IntlDurationOptsRun

/-!
Bind the harness and both modes to a conditional claim. Its premise is an observable default-hour check, with the alternate result proved explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


def verify (p : Program) := decide (p = all)

structure Passed (p : Program) : Prop where
  sites : p = all
  calls : count p = 99
  preflight : ∀ two, gate two = true ↔ two = false
  positive : ∀ two, gate two = true → Ordered two p
  alternate : Different

theorem verified {p : Program} (yes : verify p = true) : Passed p := by
  have covered : p = all := of_decide_eq_true yes
  cases covered
  exact ⟨rfl,sizes.1,gate_iff,fun _ ok => checked ok _,different⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlDurationOpts
