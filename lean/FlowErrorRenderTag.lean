import FlowErrorRenderRealm
import FlowClassOrdinaryTag

/-!
After replacing Error.prototype.toString, the next instance inherits
Object.prototype.toString and retains its Error brand. A separate run
installs a null @@toStringTag on Error.prototype itself, which lacks the
Error data slot.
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

open ErrorRender (tags tagged first second changed ownsData)

def getter (dispatch : Calls) : Flow.OrdinaryTag.Reader (List ObjectId) Empty Empty :=
  fun obj key receiver => .read fun w => AnnexIteration.read dispatch obj key receiver w.nodes.length

theorem getters (dispatch : Calls) :
    Flow.OrdinaryTag.Reads machine (tags dispatch) (getter dispatch) := by
  intro obj key receiver w status u
  rw [getter,Flow.Runs.read_iff,runs_iff,AnnexIteration.read_eq]
  rfl

def describe (dispatch : Calls) (obj : ObjectId) : Code Store V :=
  normal (Flow.OrdinaryTag.compile (tags dispatch) (getter dispatch) (.object obj))

theorem describe_iff : Trace (describe call i) h v t ↔
    Objects.Tagging.Describes (tags call) h (.object i) (.normal v,t) := by
  rw [describe,normal_iff]
  apply Flow.OrdinaryTag.described (getters call)
  intro _ _ _ _ _ _ _ _ _ proxy
  cases proxy

def defineTag : Code Store Unit := .read fun w => fetch (w.node 1) fun proto =>
  fetch (Objects.Properties.validate proto.extensible (proto.own Objects.Tagging.tagKey)
    ErrorRender.fields) fun d =>
      .write (w.setNode 1 (proto.put Objects.Tagging.tagKey d)) (.done ())

theorem installed : Trace defineTag initial () tagged := trace_iff.mpr rfl

def prototype (dispatch : Calls) : Code Store V :=
  defineTag.bind fun _ => describe dispatch 1

theorem plain (dispatch : Calls) :
    Trace (prototype dispatch) initial (text (ascii "[object Object]")) tagged :=
  then_iff.mpr ⟨_,installed,describe_iff.mpr (ErrorRender.no_error_data dispatch).2.2.2.2⟩

theorem lacks (ok : Trace (prototype call) initial v t) :
    t = tagged ∧ ownsData t 1 = false ∧ v = text (ascii "[object Object]") := by
  obtain ⟨rfl,rfl⟩ := unique (plain call) ok
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ErrorRenderComposition
