import FlowErrorRenderTag
import FlowErrorRenderInstance

/-!
The first lookup selects Error.prototype.toString. Fetch the replacement
from Object.prototype before the write. The second call performs a new
lookup on a new Error and dispatches to the tagged description.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorRenderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey)
open ErrorRender (V Store text initial make Input Assertion noGetters)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {call : Calls} {op : Methods} {v : V}
  {i : ObjectId} {x : Input} {a : Assertion} {k : Key} {n : Nat}

open ErrorRender (tags first second changed ownsData)

def replace (dispatch : Calls) : Code Store Unit :=
  (read dispatch 0 toStringKey 1).bind fun method =>
    put dispatch 1 toStringKey method 1

def reloaded (dispatch : Calls) (obj : ObjectId) : Code Store V :=
  (read dispatch obj toStringKey 2).bind fun method =>
    require (method = .object 3) (describe dispatch obj)

def twice (methods : Methods) (dispatch : Calls) (construct : Bool) : Code Store (V × V) :=
  (create dispatch construct none).bind fun obj =>
    (showError methods dispatch obj 2).bind fun old =>
      (replace dispatch).bind fun _ =>
        (create dispatch construct none).bind fun other =>
          (reloaded dispatch other).bind fun current => .done (old,current)

theorem switched (methods : Methods) (dispatch : Calls) (construct : Bool) :
    Trace (twice methods dispatch construct) initial
      (text defaultName,text (ascii "[object Error]")) second := by
  obtain ⟨made,method,answer,source,written,another,_,_,_,newMethod,newAnswer⟩ :=
    ErrorRender.switched construct methods dispatch
  have change : Trace (replace dispatch) first () ErrorRender.changed :=
    bind_iff.mpr ⟨_,_,read_iff.mpr source,put_iff.mpr written⟩
  have final : Trace (reloaded dispatch 6) second (text (ascii "[object Error]")) second := by
    refine bind_iff.mpr ⟨_,_,read_iff.mpr newMethod,?_⟩
    rw [require,ite_eq_left rfl]
    exact describe_iff.mpr newAnswer
  refine bind_iff.mpr ⟨_,_,create_iff.mpr made,?_⟩
  refine bind_iff.mpr ⟨_,_,show_error method (Objects.ErrorText.invoke_iff.mp answer),?_⟩
  exact then_iff.mpr ⟨_,change,bind_iff.mpr ⟨_,_,create_iff.mpr another,
    bind_iff.mpr ⟨_,_,final,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

theorem retained {b : Bool} {r : V × V} (ok : Trace (twice op call b) initial r t) :
    t = second ∧ ownsData t 5 = true ∧ ownsData t 6 = true ∧ ErrorRender.changed.node 6 = none ∧
    r = (text defaultName,text (ascii "[object Error]")) := by
  obtain ⟨rfl,rfl⟩ := unique (switched op call b) ok
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ErrorRenderComposition
