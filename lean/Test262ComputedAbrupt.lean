import Test262ComputedAbruptRead
import Test262ComputedAbruptObserve

/-!
A successful profile check proves an exact constructor match on every
assert.throws callback and a short circuit before the property continuation.
Assumes the pinned fresh Script realm and unmodified intrinsic definitions.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

def Program.run (p : Program) : Option (List Observation × Store) :=
  let (s,h) := prepare p.setup
  observeAll s h p.assertions

def Program.check (p : Program) : Bool := !p.assertions.isEmpty && p.run.isSome

def Program.Success (p : Program) : Prop :=
  p.assertions ≠ [] ∧ ∃ trace last, Checked (prepare p.setup).1 (prepare p.setup).2
    p.assertions trace last

theorem Program.success {p : Program} (ok : p.check = true) : p.Success := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨?_,?_⟩
  · intro nil
    rw [nil] at ok
    cases ok.1
  · cases ran : p.run with
    | none => rw [ran] at ok; cases ok.2
    | some pair =>
      obtain ⟨trace,last⟩ := pair
      exact ⟨trace,last,checked ran⟩

theorem Program.Success.exact {p : Program} (ok : p.Success) :
    ∃ trace last, Checked (prepare p.setup).1 (prepare p.setup).2 p.assertions trace last ∧
      trace.length = p.assertions.length ∧
      trace.map Observation.error = p.assertions.map Assertion.expected := by
  obtain ⟨_,trace,last,proof⟩ := ok
  exact ⟨trace,last,proof,proof.count,proof.expected⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.Classes.KeyAbrupt
