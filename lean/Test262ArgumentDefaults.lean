import Test262ArgumentDefaultsCall

/-!
All checks refer to the same Script text. The strict and sloppy variants
use separate body and outer execution modes on fresh arguments objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

def Program.accepts (p : Program) (strict : Bool) : Bool := (p.run strict).isSome

def Program.check (p : Program) : Bool :=
  p.valid && p.safe && p.accepts false && p.accepts true

def Program.Success (p : Program) (strict : Bool) : Prop :=
  p.valid = true ∧ p.safe = true ∧ ∃ r, Completed p strict r

theorem Program.success {p : Program} (ok : p.check = true) (strict : Bool) :
    p.Success strict := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have accepted : (p.run strict).isSome = true := by
    cases strict
    · exact ok.1.2
    · exact ok.2
  refine ⟨ok.1.1.1,ok.1.1.2,?_⟩
  cases done : p.run strict with
  | none => rw [done] at accepted; cases accepted
  | some r => exact ⟨r,completed done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success strict

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok strict⟩
end JsProof.Test262.ArgumentDefaults
