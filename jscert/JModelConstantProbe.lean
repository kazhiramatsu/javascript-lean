import Test262Constants
import FlowIntrinsicVerifyFrozen
import FlowPropertiesState

/-!
Execute the helper's real write, readback, restoration and delete steps.
A mutable binding loses precisely the tested property. A frozen one
keeps its entire original heap, including the surrounding host state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ConstantHelper
open Test262 Test262.Constants Objects
open PropertyComposition (Invocation)
open Flow (Runs Plan)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit} {call : Calls S}
  {ids : Addresses} {h t : Heap S} {o : Object} {k : Key}
  {site : Constants.Site} {statement : Constants.Statement}
  {strict : Bool} {input src : String}

def probe (call : Calls S) (ids : Addresses) (site : Constants.Site) (k : Key) :
    PropertyComposition.Code S :=
  if site.mutable then
    PropertyComposition.probe call (ids site.holder) k (site.slot.value ids) site.slot.trial true
  else IntrinsicProbe.frozen call (ids site.holder) k (site.slot.value ids) site.slot.trial

theorem probe_iff :
    (∃ t, Runs sys (probe call ids site k) h () t) ↔ site.probe ids call h k := by
  rw [probe,Site.probe]
  cases site.mutable with
  | true => exact exists_congr fun _ => PropertyComposition.probe_iff
  | false =>
    constructor
    · rintro ⟨_,run⟩
      exact (IntrinsicProbe.frozen_iff.mp run).1
    · exact fun ok => ⟨h,IntrinsicProbe.frozen_iff.mpr ⟨ok,rfl⟩⟩

def after (h : Heap S) (ids : Addresses) (site : Constants.Site) (o : Object) (k : Key) :=
  if site.mutable then h.setNode (ids site.holder) (o.erase k) else h

theorem final_heap (node : h.node (ids site.holder) = some o)
    (run : Runs sys (probe call ids site k) h () t) : t = after h ids site o k := by
  unfold probe at run
  rw [after]
  cases flag : site.mutable with
  | false =>
    rw [flag] at run
    exact (IntrinsicProbe.frozen_iff.mp run).2
  | true =>
    rw [flag] at run
    obtain ⟨_,hit,_,eq⟩ := PropertyComposition.final_heap (PropertyComposition.probe_iff.mp run)
    cases Option.some.inj (node.symm.trans hit)
    exact eq

theorem invoke (valid : Constants.Executes statement site)
    (node : h.node (ids site.holder) = some o)
    (entry : o.own statement.base.key = some (site.descriptor ids)) :
    Runs sys (probe call ids site statement.base.key) h ()
      (after h ids site o statement.base.key) := by
  obtain ⟨t,run⟩ := (probe_iff (sys := sys)).mpr (valid S call h ids o node entry)
  rw [← final_heap node run]
  exact run

end JsProof.JSCert.Registered.ConstantHelper
