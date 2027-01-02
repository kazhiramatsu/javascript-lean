import JModelAtomicGate
import Test262AtomicRevalidate

/-!
Validate the original view and perform the index conversion first.
After it changes the capacity, the saved location is checked against
the resized buffer. Revision selection is explicit at this point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicResizeGate
open Test262 Test262.AtomicRevalidate
open Objects.TypedArrays (Element)
open AsyncMachine (Ends)
open Flow.Linear (Code effect fetch)
variable {p : AtomicRevalidate.Program} {e : Element} {q : Stage}
    {r : Revision} {n : Nat} {out : Checkpoint} {op : AtomicCell.Step}

def inspect (p : AtomicRevalidate.Program) (r : Revision) (q : Stage) (e : Element) :
    Code AtomicRevalidate.Effects Checkpoint :=
  (AtomicGate.check p.op ⟨some (q.record e),false⟩ (q.valueOf e)).bind fun
    | .error _ => .blocked "no saved location"
    | .ok loc => fetch (p.operation e) fun step =>
      .read fun s =>
        .done ⟨loc,step,gate r loc.record.view loc.offset s.capacity.bytes,s⟩

def Probe (p : AtomicRevalidate.Program) (r : Revision) (q : Stage) (e : Element)
    (n : Nat) (out : Checkpoint) :=
  Ends (inspect p r q e) ⟨q.extent e.bytes,n⟩ out out.state

theorem probe_iff : Probe p r q e n out ↔ p.probe r q e n = some out := by
  rw [Probe,AsyncMachine.relation,Flow.Linear.runs_iff,inspect,Flow.Linear.sequence,
    AtomicGate.exact_effect,Program.probe]
  cases AtomicAccess.access p.op ⟨some (q.record e),false⟩ (q.valueOf e) ⟨q.extent e.bytes,n⟩ with
  | mk result s =>
    cases result with
    | error _ =>
      constructor <;> intro h <;> cases h
    | ok loc =>
      cases p.operation e with
      | none => constructor <;> intro h <;> cases h
      | some step =>
        constructor <;> intro h <;> cases h <;> rfl

theorem draft (kind : AtomicCell.lane e = true) (picked : p.operation e = some op)
    (q : Stage) (n : Nat) :
    Probe p .draft q e n ⟨q.location e,op,q.expected,⟨q.resized e.bytes,n+1⟩⟩ :=
  probe_iff.mpr (stage_success kind picked q n)

theorem edition (kind : AtomicCell.lane e = true) (picked : p.operation e = some op)
    (wide : 1 < e.bytes) :
    Probe p .published .second e 0 ⟨Stage.second.location e,op,.proceed,
      ⟨Stage.second.resized e.bytes,1⟩⟩ ∧
    Probe p .draft .second e 0 ⟨Stage.second.location e,op,.error .rangeError,
      ⟨Stage.second.resized e.bytes,1⟩⟩ ∧
    Stage.second.after e.bytes < Stage.second.address e.bytes + e.bytes := by
  obtain ⟨old,new,gap⟩ := published_gap kind picked wide
  exact ⟨probe_iff.mpr old,probe_iff.mpr new,gap⟩

end JsProof.JSCert.Registered.AtomicResizeGate
