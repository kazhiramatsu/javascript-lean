import FlowArrayFromArray
import FlowArrayFromDrive
import FlowLinearIsolate

/-! Two destination protocols with a common constructor interface.
A caller can retain the complete heap and the failure site for further
instructions, or isolate the call and inspect the returned snapshot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.Assignment.Closing (Hooks)
open Linear (insist fetch)
open Test262.TypedIntrinsic (dispatch dispatches)

abbrev Construct (S : Type) :=
  Objects.Value → Option Nat → Code (Heap S) (Objects.Completion ObjectId)

def target (hooks : Hooks S) (ctor : Construct S) (array : Prop) [Decidable array] :
    Port S where
  length := lengthOf hooks
  construct := ctor
  define := if array then arrayDefine else ordinaryDefine
  finish := if array then arrayLength else ordinaryLength hooks

theorem models (hooks : Hooks S) (ctor : Construct S) (array : Prop) [Decidable array]
    (create : Heap S → Objects.Value → Option Nat → Option (Objects.Outcome S ObjectId))
    (built : ∀ c size h, effect (ctor c size) h = create h c size) :
    Models (target hooks ctor array)
      ⟨hooks,ArrayFrom.lengthOf hooks,create,
        if array then ArrayFrom.arrayDefine else ArrayFrom.ordinaryDefine,
        if array then ArrayFrom.arrayLength else ArrayFrom.ordinaryLength hooks⟩ := by
  constructor
  · exact length_effect hooks
  · exact built
  · intro i k v h
    dsimp only [target]
    by_cases a : array
    · rw [ite_eq_left a,ite_eq_left a]; exact array_define i k v h
    · rw [ite_eq_right a,ite_eq_right a]; exact ordinary_define i k v h
  · intro i n h
    dsimp only [target]
    by_cases a : array
    · rw [ite_eq_left a,ite_eq_left a]; exact array_length i n h
    · rw [ite_eq_right a,ite_eq_right a]; exact ordinary_length hooks i n h

def attempt (port : Port S) (ctx : Context) (ops : Ops S) (n : Nat) (h : Heap S) :
    Code Unit (End S) :=
  (Linear.isolate h (drive port ctx ops n .start)).bind fun result =>
    .done ⟨result.1.1,result.1.2,result.2⟩

theorem attempt_iff {port : Port S} (ok : Models port ops) :
    Runs machine (attempt port ctx ops fuel h) () out () ↔
      ArrayFrom.run ctx ops fuel h .start = some out := by
  rw [attempt,Runs.bind_iff,← bounded_iff ok,Bounded,VM.execution_iff]
  constructor
  · rintro ⟨⟨⟨site,status⟩,t⟩,⟨⟩,did,done⟩
    cases done
    exact (Linear.isolate_iff.mp did).1
  · intro did
    exact ⟨_,(),Linear.isolate_iff.mpr ⟨did,rfl⟩,.done⟩

end JsProof.Flow.FromPlan
