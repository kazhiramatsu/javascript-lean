import Test262FunctionStaticNameFields

/-! The Name property can be a method, the result of invoking a getter, or the inferred class name. Descriptor queries select the getter or setter identity without an invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (Channel)
open Test262.Properties (same same_iff)

structure Query where
  channel : Channel
  typeInspection : Bool
  expected : Text
  deriving Lean.ToExpr

def actual (q : Query) (v : V) := if q.typeInspection then typeOf v else some v

def observe (d : Definition) (h : Store) (q : Query) : Option Unit := do
  let x ← fetch d h q.channel
  let y ← actual q x
  guard (same y (.primitive (.text q.expected)))

def Observed (d : Definition) (h : Store) (q : Query) :=
  ∃ x, Fetched d h q.channel x ∧ actual q x = some (.primitive (.text q.expected))

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

theorem observed {d h q u} (ok : observe d h q = some u) : Observed d h q := by
  obtain ⟨x,read,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,applied,r⟩ := Assign.bind_some_iff.mp r
  rw [(same_iff _ _).mp (guarded r)] at applied
  exact ⟨x,fetched read,applied⟩

def inspect (d : Definition) (h : Store) : List Query → Option Unit
  | [] => some ()
  | q::qs => do
    let _ ← observe d h q
    inspect d h qs

theorem inspected {d h qs u} (ok : inspect d h qs = some u) :
    ∀ q ∈ qs, Observed d h q := by
  induction qs with
  | nil => intro _ mem;cases mem
  | cons q qs ih =>
    obtain ⟨_,head,tail⟩ := Assign.bind_some_iff.mp ok
    intro item mem
    cases mem with
    | head => exact observed head
    | tail _ h => exact ih tail _ h

theorem callable {d h ch}
    (ok : Observed d h ⟨ch,true,ascii "function"⟩) :
    Fetched d h ch (.object fn) := by
  obtain ⟨_,hit,fnType⟩ := ok
  rw [function_type fnType] at hit
  exact hit

end JsProof.Test262.FunctionStaticName
