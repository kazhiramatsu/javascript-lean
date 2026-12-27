import Test262ClassReturnParse
import Test262ClassReturnObserve

/-!
A result covers every call and assertion in the Script. Error provenance
is a part of the construction judgment. Unknown or unsupported transitions
return none and cannot establish an expected exception.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

def Program.run (p : Program) : Option State := do
  let initial ← prepare p
  let result ← begin p.definition initial p.construction
  runChecks result p.assertions

def Program.check (p : Program) : Bool := p.valid && p.run.isSome

def Program.Success (p : Program) : Prop :=
  p.valid = true ∧ ∃ initial result final,
    prepare p = some initial ∧ Started p.definition initial p.construction result ∧
    Verified result p.assertions final

theorem Program.success {p : Program} (ok : p.check = true) : p.Success := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some final =>
    rw [run] at ran
    obtain ⟨_,ready,ran⟩ := splitBind ran
    obtain ⟨_,startedOk,rest⟩ := splitBind ran
    exact ⟨_,_,_,ready,started startedOk,verified rest⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.Classes.Derived
