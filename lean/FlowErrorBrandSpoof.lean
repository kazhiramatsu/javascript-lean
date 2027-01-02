import FlowErrorBrandCreate
import FlowErrorRenderTag
import FlowClassLineage

/-!
Evaluate the stack initializer on a distinct genuine Error. The
sparse model returns undefined. The continuation separately handles
every value returned by a successful implementation-specific stack
read. The tag can present the object as Error without adding ErrorData.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorBrandComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open ErrorRender (text noGetters ownsData)
open ErrorIdentity (V Store Target Subject Check Profile Ready seed ready)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {obj : Objects.Object} {b : Bool} {r : Target} {k : ErrorIdentity.Kind}

open ErrorIdentity (sample partialObject fakeId unfinished staged disguised stackKey asError)
open ErrorRenderComposition (read read_iff put put_iff describe describe_iff)

def stackProperty (obj : ObjectId) (value : V) : Code Store Unit := .read fun w =>
  fetch (w.node obj) fun current =>
    fetch (Objects.Properties.validate current.extensible (current.own stackKey)
      (.full (.fresh value))) fun descriptor =>
    .write (w.setNode obj (current.put stackKey descriptor)) (.done ())

theorem stacked (value : V) :
    Trace (stackProperty fakeId value) sample.2 () (staged value) := trace_iff.mpr rfl

def copy (dispatch : ErrorRenderComposition.Calls) (obj : ObjectId) (value : V) :
    Code Store Bool :=
  (stackProperty obj value).bind fun _ =>
    (put dispatch obj Objects.Tagging.tagKey asError 3).bind fun _ =>
      brand (.object obj)

theorem copied (dispatch : ErrorRenderComposition.Calls) (value : V) :
    Trace (copy dispatch fakeId value) sample.2 false (disguised value) := by
  obtain ⟨_,_,_,_,written,_,_,neg⟩ := ErrorIdentity.copy_fails value dispatch
  exact then_iff.mpr ⟨_,stacked value,then_iff.mpr
    ⟨_,put_iff.mpr written,brand_iff.mpr ⟨neg,rfl⟩⟩⟩

def fake (dispatch : ErrorRenderComposition.Calls) : Code Store Bool :=
  (place false partialObject).bind fun obj =>
    (create .here (.basic .error)).bind fun
      | .object j => (read dispatch j stackKey 3).bind (copy dispatch obj)
      | _ => .blocked "Error construction did not return an object"

theorem attempted (dispatch : ErrorRenderComposition.Calls) :
    Trace (fake dispatch) seed false (disguised .undef) := by
  have allocated : Trace (place false partialObject) seed fakeId unfinished := place_iff.mpr rfl
  have made : Trace (create .here (.basic .error)) unfinished
      (.object unfinished.nodes.length) sample.2 :=
    (create_iff (ready.placed false partialObject)).mpr rfl
  refine bind_iff.mpr ⟨_,_,allocated,bind_iff.mpr ⟨_,_,made,?_⟩⟩
  exact bind_iff.mpr ⟨_,_,read_iff.mpr (ErrorIdentity.absent_read dispatch),copied dispatch _⟩

def Fake (answer : Bool) :=
  (∀ dispatch, ∃ final, Trace (fake dispatch) seed answer final) ∧
  ∀ dispatch stack, ∃ final, Trace (copy dispatch fakeId stack) sample.2 answer final

theorem fake_iff : Fake b ↔ b = false := by
  constructor
  · intro ok
    obtain ⟨_,path⟩ := ok.1 noGetters
    exact (unique path (attempted noGetters)).1
  · rintro rfl
    exact ⟨fun d => ⟨_,attempted d⟩,fun d stack => ⟨_,copied d stack⟩⟩

theorem presentation (dispatch : ErrorRenderComposition.Calls) (stack : V) :
    Trace (Flow.PrototypeGraph.inherited (ErrorRender.tags dispatch).realm
        (.object (Target.here.proto (.basic .error))) (.object fakeId))
      (staged stack) (.normal true) (staged stack) ∧
    Trace (describe dispatch fakeId) (disguised stack) (text (ascii "[object Error]"))
      (disguised stack) ∧
    Trace (brand (.object fakeId)) (disguised stack) false (disguised stack) := by
  obtain ⟨_,ancestry,_,_,_,_,display,neg⟩ := ErrorIdentity.copy_fails stack dispatch
  refine ⟨?_,describe_iff.mpr display,brand_iff.mpr ⟨neg,rfl⟩⟩
  rw [Trace,trace_iff,Flow.PrototypeGraph.inherited_effect]
  exact ancestry

end JsProof.Test262.ErrorBrandComposition
