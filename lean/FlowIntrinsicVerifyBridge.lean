import FlowIntrinsicChecks
import FlowPropertiesSteps
import FlowComponent
import Test262ConstantProbe

/-!
Use the ordinary-property helper's request alphabet and heap for the
whole script. Read-only assertions have no external requests. Thus the
embedding is valid for any policy and its projection returns the entire
heap, including unrelated state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicProbe
open Objects PropertyComposition Properties
open IntrinsicOwn (HasSlot)
open GeneratorMeta (V)
open Flow (Runs)
open Flow.ObjectEffect (lift normal require normal_iff inspect_iff require_iff)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {h t u : Heap S} {i : ObjectId} {k : Key} {old trial : V} {o : Object}
  {call : Calls S}

def bridge : Flow.Component (Heap S) Empty Unit (Heap S) Invocation Unit where
  view := id
  put := fun _ t => t
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := Empty.elim
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

theorem fits : bridge.Fits IntrinsicPlans.system sys :=
  ⟨(fun q => nomatch q),fun q => nomatch q⟩

theorem embed_iff {op : IntrinsicPlans.Code S Unit} :
    Runs sys (bridge.lift id op) h () t ↔ Runs IntrinsicPlans.system op h () t := by
  rw [fits.runs_iff]
  exact ⟨And.left,fun run => ⟨run,rfl⟩⟩

def locked (i : ObjectId) (k : Key) (old : V) : Code S :=
  bridge.lift id (IntrinsicPlans.expect (IntrinsicPlans.descriptor i k)
    (.data old false false false))

theorem locked_iff : Runs sys (locked i k old) h () t ↔
    HasSlot h i k (.data old false false false) ∧ h = t :=
  embed_iff.trans (IntrinsicPlans.Checks.slot _ _ _)

def retain (i : ObjectId) (k : Key) : Code S :=
  normal (lift (fun h => Properties.delete h i k)) fun gone => require (!gone)

theorem retain_iff :
    Runs sys (retain i k) h () t ↔ Properties.delete h i k = some (.normal false,t) := by
  rw [retain,normal_iff]
  constructor
  · rintro ⟨b,u,act,eq⟩
    obtain ⟨no,rfl⟩ := require_iff.mp eq
    cases b with
    | false => exact Runs.action_iff.mp act
    | true => cases no
  · intro gone
    exact ⟨false,t,Runs.action_iff.mpr gone,require_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.IntrinsicProbe
