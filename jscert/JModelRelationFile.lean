import JModelRelationScript
import JModelPipeline

/-!
The file reader shares the mode and exact Script source with the
comparison plan. Only the all-modes profile quantifies over both modes.
A caught exception must be attributable to the expression under test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

def Finished (strict : Bool) (p : RelationOrder.Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) (initial (!strict))) (Flow.VM.start (.done ()) t)

theorem finished : Finished strict p ↔ ∃ t, RelationOrder.Runs (!strict) p t :=
  exists_congr fun _ => Flow.VM.execution_iff.trans planned

theorem raised (passed : Finished strict p) (probe : RelationOrder.Statement.attempt b e ∈ p) :
    ∃ h t, Flow.Runs machine (compare b) h .typeError t ∨
      ∃ x, Flow.Runs machine (compare b) h (.throwValue x) t := by
  obtain ⟨_,ran⟩ := finished.mp passed
  obtain ⟨h,_,attempted⟩ := ran.throws probe
  obtain ⟨t,error|⟨x,value⟩⟩ := abrupt_required attempted
  · exact ⟨h,t,.inl (compared.mpr error)⟩
  · exact ⟨h,t,.inr ⟨x,compared.mpr value⟩⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (w : W) :
    RelationOrder.Pass strict src ↔
    Accepted sys w RelationOrder.lex RelationOrder.parse strict src (Finished strict) := by
  rw [accepted_iff,RelationOrder.Pass]
  constructor
  · rintro ⟨ts,p,t,tokens,parsed,ran⟩
    exact ⟨ts,p,tokens,parsed,finished.mpr ⟨t,ran⟩⟩
  · rintro ⟨ts,p,tokens,parsed,passed⟩
    obtain ⟨t,ran⟩ := finished.mp passed
    exact ⟨ts,p,t,tokens,parsed,ran⟩

end JsProof.JSCert.Registered.OperandOrder
