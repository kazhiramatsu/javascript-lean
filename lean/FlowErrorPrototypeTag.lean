import FlowErrorPrototypeFixed
import FlowErrorRenderReplace
import FlowClassLineage

/-!
The descriptor checks use the sparse native-family realm. The display
cases use the smaller prototype fixture. The non-callable test first
resolves its object in the latter fixture and then checks the matching
role in the former, as in the original projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorPrototypeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.Conversion (toStringKey valueOfKey)
open ErrorPrototype (V Store ctor protoId base instanceHeap modified prototype)
open ErrorRender (text noGetters tags)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {S : Type} {w u : Heap S} {i : ObjectId} {v : V} {b : Bool} {n : Nat}

open ErrorRenderComposition (Calls read read_iff replace describe describe_iff)
open ErrorPrototype (h update)
open Flow.PrototypeGraph (inherited inherited_effect coerce coerce_effect)

def parent (dispatch : Calls) :=
  inherited (tags dispatch).realm (.object 0) (.object 1)

theorem parent_iff {dispatch : Calls} :
    Trace (parent dispatch) base (.normal true) base ↔
      Objects.Lineage.isPrototypeOf (tags dispatch).realm base (.object 0) (.object 1) =
        some (.normal true,base) := by
  rw [Trace,trace_iff,parent,inherited_effect]

def attempt : Code (Heap Unit) (Objects.Completion V) :=
  (isolate base (read noGetters 4 prototype 1)).bind fun result =>
    require (result.1 = .object 1) <|
      if (ErrorFamily.initialRole protoId).callable then
        .blocked "callable prototype outside the selected family"
      else .done .typeError

theorem rejected : Trace attempt h .typeError h := by
  have read := (ErrorPrototype.no_call .error).1
  refine bind_iff.mpr ⟨_,_,isolate_trace.mpr ⟨read_iff.mpr read,rfl⟩,?_⟩
  exact trace_iff.mpr rfl

def display (dispatch : Calls) (obj : ObjectId) (fuel : Nat) : Code Store V :=
  (read dispatch obj toStringKey fuel).bind fun method =>
    require (method = .object 3) (describe dispatch obj)

theorem display_trace {dispatch : Calls} {obj fuel} {w : Store}
    (got : Objects.Get dispatch w obj toStringKey (.object obj) fuel (.normal (.object 3),w))
    (tag : Objects.Tagging.run (tags dispatch) w (.object obj) = some (.normal v,w)) :
    Trace (display dispatch obj fuel) w v w := by
  refine bind_iff.mpr ⟨_,_,read_iff.mpr got,?_⟩
  rw [require,ite_eq_left rfl]
  exact describe_iff.mpr (Objects.Tagging.sound tag)

def tag (dispatch : Calls) :=
  (replace dispatch).bind fun _ => display dispatch 1 1

theorem ordinary (dispatch : Calls) :
    Trace (tag dispatch) base (text (ascii "[object Object]")) (update base) := by
  obtain ⟨method,set,read,_,answer⟩ := ErrorPrototype.tag_object dispatch
  exact then_iff.mpr ⟨_,bind_iff.mpr ⟨_,_,read_iff.mpr method,ErrorRenderComposition.put_iff.mpr set⟩,
    display_trace read answer⟩

theorem tag_iff {s : Text} :
    (∀ dispatch, Trace (tag dispatch) base (text s) (update base)) ↔ ErrorPrototype.ObjectTag s := by
  rw [ErrorPrototype.tag_object_iff]
  constructor
  · intro path
    exact Values.Datum.text.inj (Objects.Value.primitive.inj ((unique (path noGetters)
      (ordinary noGetters)).1))
  · rintro rfl; exact ordinary

end JsProof.Test262.ErrorPrototypeComposition
