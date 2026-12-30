import Test262DateHintMutableDescriptor

/-! Execute all phases, keeping earlier mutations and fresh error
allocations. Conversion on Date does not depend on the clock reading. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

structure Program where
  early : List Command
  text : Datum
  value : Datum
  borrowed : List Command
  direct : List Command
  surface : Surface
  deriving Lean.ToExpr

def trace (p : Program) : Option Unit := do
  let first ← run start p.early
  let second ← run (plain first p.text p.value) p.borrowed
  guard (required second.heap 0 (key "prototype") (.object 1))
  let last ← run (makeDate second) p.direct
  inspect last p.surface

def check (p : Program) := (trace p).isSome

def Verified (p : Program) : Prop :=
  Captured start.heap ∧ ∃ first obj second, ∃ date last : State,
    History start p.early first ∧ Plain first p.text p.value obj ∧
    History obj p.borrowed second ∧
    (∀ now : Reading, DateRealm.Created DateHintRealm.realm (empty second)
      (.finite now.milliseconds) date.receiver (withClock date now)) ∧
    History date p.direct last ∧ Observed last p.surface

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases h : trace p with
  | none => rw [h] at ok; cases ok
  | some u =>
    obtain ⟨first,early,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨second,borrowed,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,ready,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨last,direct,post⟩ := Assign.bind_some_iff.mp h
    exact ⟨captured,first,_,second,makeDate second,last,history early,
      plainCreated _ _ _,history borrowed,dateCreated (guarded ready),history direct,
      observed post⟩

end JsProof.Test262.DateHintMutable
