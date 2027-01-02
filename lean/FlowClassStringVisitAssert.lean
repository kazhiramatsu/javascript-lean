import FlowClassStringVisitLogs

/-! The return value and updates used by the two sets of assertions are derived from a single execution. The timeline remains observable even on a caught throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

open StringScripts (Observed)
open StringScripts.StringFlow (observed_iff)

def evaluate (p : Program) (i : ObjectId) (x : Frame) : Code (Strings.Trace State) :=
  .read fun h =>
  insist (decide (h.extra.read p.layout.receiver = some (.object i))) <|
  (invoke x i p.method).bind fun out =>
  (validate p h out).bind fun _ => .done out

def Evidence (p : Program) (i : ObjectId) (x : Frame) (out : Strings.Trace State) : Prop :=
  x.heap.extra.read p.layout.receiver = some (.object i) ∧
  Executes (ops x.methods i) x.heap (p.method.plan (.object i) []) out ∧
  Observed out p.expected ∧ ∃ updates, Written x.heap out.heap updates ∧
    Agreed x.heap out.heap updates p.observations

theorem evaluate_iff {p i x out t} :
    Runs machine (evaluate p i x) x.heap out t ↔ Evidence p i x out ∧ t = out.heap := by
  rw [evaluate,Runs.read_iff,insisting,decide_eq_true_eq]
  constructor
  · rintro ⟨seen,step⟩
    obtain ⟨tr,h,called,rest⟩ := Runs.bind_iff.mp step
    obtain ⟨_,_,test,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨ran,rfl⟩ := invoke_iff.mp called
    obtain ⟨ok,eq⟩ := (validate_effect ..).run.mp test
    obtain ⟨result,flags⟩ := (Bool.and_eq_true ..).mp ok
    obtain ⟨updates,writes⟩ := retained ran
    exact ⟨⟨seen,ran,observed_iff.mp result,updates,writes,(agreed_iff writes).mp flags⟩,eq⟩
  rintro ⟨⟨seen,ran,observed,updates,writes,matched⟩,rfl⟩
  have test := (Bool.and_eq_true ..).mpr
    ⟨observed_iff.mpr observed,(agreed_iff writes).mpr matched⟩
  exact ⟨seen,.bind (invoke_iff.mpr ⟨ran,rfl⟩)
    (.bind ((validate_effect ..).run.mpr ⟨test,rfl⟩) .done)⟩

end JsProof.Test262.StringVisit.VisitFlow
