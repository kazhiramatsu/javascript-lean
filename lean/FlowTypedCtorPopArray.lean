import FlowClassEditEnds
import FlowClassEditWalk
import FlowTypedArrayMember
import FlowClassLinearFallback
import Test262TypedCtorPop

/-! Instantiate the ordinary array mutation machine for the replacement
next method. Even its terminating call performs an empty pop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPopComposition
open TypedCtorPop
open TypedCtorObject (Memory answer)
open TypedStaticGate.Id (src iter openIt)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code machine expansion effect sequence fetch)
open Flow (Runs)
open GeneratorMeta (V)
variable {h t : Memory} {v : V} {p : TypedCtorPop.Program}
open Flow.ObjectEffect (lift atomic)
open Flow.EditSchedule (Methods Models ends ends_iff walk walked)

def edits : Methods TypedCtorObject.State Empty Empty where
  base := {
    box := fun v => lift fun h => action.base.box h v
    get := fun i key => .read fun h => TypedIntrinsic.read ArraySize.inert i key h.nodes.length
    has := fun i key => lift fun h => action.base.has h i key
    convert := fun v => lift fun h => action.base.convert h v }
  allocate i n := lift fun h => action.allocate h i n
  create i k v := lift fun h => action.create h i k v
  put i key v := lift fun h => action.put h i key v
  erase i key := lift fun h => action.erase h i key

theorem edits_model : Models machine edits action := by
  refine ⟨⟨fun v => atomic (fun h => action.base.box h v),?_,
    fun i k => atomic (fun h => action.base.has h i k),
    fun v => atomic (fun h => action.base.convert h v)⟩,
    fun i n => atomic (fun h => action.allocate h i n),
    fun i k v => atomic (fun h => action.create h i k v),
    fun i k v => atomic (fun h => action.put h i k v),
    fun i k => atomic (fun h => action.erase h i k)⟩
  intro i key h out t
  rw [edits,Runs.read_iff,TypedIntrinsic.read_iff,Objects.get_iff]
  rfl

def Pop (h : Memory) (v : V) (t : Memory) :=
  ∃ plan mid actions,
    Flow.VM.Trace expansion (Flow.VM.start (ends edits .pop (.object values) []) h)
      (Flow.VM.start (.done (.normal plan)) mid) ∧
    Flow.VM.Trace expansion (Flow.VM.start (walk edits plan.script) mid)
      (Flow.VM.start (.done ⟨.normal (),t,actions⟩) t) ∧ plan.answer = v

theorem pop_iff : Pop h v t ↔ pop h = some (v,t) := by
  constructor
  · rintro ⟨plan,mid,actions,first,last,rfl⟩
    have prepared := (ends_iff edits_model .pop (.object values) []).mp
      (Flow.VM.execution_iff.mp first)
    have changed := Objects.ArrayEdit.perform_iff.mpr ((walked edits_model).mp last).1
    dsimp only at prepared
    rw [pop,prepared]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [changed]
    rfl
  · intro ok
    obtain ⟨plan,mid,actions,first,last,returned⟩ := popped ok
    exact ⟨plan,mid,actions,Flow.VM.execution_iff.mpr
      ((ends_iff edits_model .pop (.object values) []).mpr first),
      (walked edits_model).mpr ⟨last,rfl⟩,returned⟩

theorem final_pop {out : Objects.Outcome TypedCtorObject.State V}
    (empty : IteratorPlan.staticRead h values Objects.Assign.lengthKey =
      some (Objects.TypedArrays.Species.number 0)) (ran : advanced h = some out) :
    ∃ t, Pop h .undef t ∧ out = answer t none := by
  obtain ⟨g,step,done⟩ := last_pop empty ran
  exact ⟨g,pop_iff.mpr step,done⟩

end JsProof.Test262.TypedCtorPopComposition
