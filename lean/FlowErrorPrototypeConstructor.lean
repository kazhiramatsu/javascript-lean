import FlowErrorPrototypeTag

/-!
Construct through the prototype's constructor and check that the new
instance resolves the same constructor. The second display is on the
result of valueOf. It has its own method lookup on the modified heap.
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

open ErrorRenderComposition (Calls read read_iff create create_iff replace put_iff)
open ErrorPrototype (key)
open Flow.PrototypeGraph (inherited inherited_effect coerce coerce_effect)

def make (dispatch : Calls) : Code Store ObjectId :=
  (read dispatch 1 key 1).bind fun constructor =>
    require (constructor = .object 4) <|
    (create dispatch true none).bind fun obj => .read fun w =>
      insist (ErrorRender.ownsData w obj) <|
        (read dispatch obj key 2).bind fun inheritedCtor =>
          require (inheritedCtor = constructor) <|
          (inherited (tags dispatch).realm (.object 1) (.object obj)).bind fun
            | .normal true => .done obj
            | _ => .blocked "prototype not inherited"

theorem made (dispatch : Calls) : Trace (make dispatch) base 6 instanceHeap := by
  obtain ⟨method,newObj,_,role,lookup,ancestry,_⟩ := ErrorPrototype.instance_tag dispatch
  refine bind_iff.mpr ⟨_,_,read_iff.mpr method,?_⟩
  rw [require,ite_eq_left rfl]
  refine bind_iff.mpr ⟨_,_,create_iff.mpr newObj,?_⟩
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff,
    insist,ite_eq_left role]
  refine bind_iff.mpr ⟨_,_,read_iff.mpr lookup,?_⟩
  rw [require,ite_eq_left rfl,Trace,trace_iff,sequence,inherited_effect,ancestry]
  rfl

def both (dispatch : Calls) (obj : ObjectId) : Code Store (V × V) :=
  (display dispatch obj 2).bind fun direct =>
    (read dispatch obj valueOfKey 3).bind fun method =>
      require (method = .object 5) <|
      (coerce (tags dispatch).realm (.object obj)).bind fun
        | .normal self =>
          (display dispatch self 2).bind fun indirect => .done (direct,indirect)
        | _ => .blocked "valueOf did not return an object"

def constructor (dispatch : Calls) : Code Store (V × V) :=
  (make dispatch).bind fun obj => (replace dispatch).bind fun _ => both dispatch obj

theorem called (dispatch : Calls) :
    Trace (constructor dispatch) base
      (text (ascii "[object Error]"),text (ascii "[object Error]")) modified := by
  obtain ⟨_,_,_,_,_,_,fn,set,get,tag1,method,receiver,again,tag2⟩ :=
    ErrorPrototype.instance_tag dispatch
  have write : Trace (replace dispatch) instanceHeap () modified :=
    bind_iff.mpr ⟨_,_,read_iff.mpr fn,put_iff.mpr set⟩
  have value : Trace (coerce (tags dispatch).realm (.object 6)) modified (.normal 6) modified := by
    rw [Trace,trace_iff,coerce_effect]
    exact receiver
  refine bind_iff.mpr ⟨_,_,made dispatch,then_iff.mpr ⟨_,write,?_⟩⟩
  refine bind_iff.mpr ⟨_,_,display_trace get tag1,bind_iff.mpr ⟨_,_,read_iff.mpr method,?_⟩⟩
  rw [require,ite_eq_left rfl]
  exact bind_iff.mpr ⟨_,_,value,bind_iff.mpr ⟨_,_,display_trace again tag2,
    done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem constructor_iff {a b : Text} :
    (∀ dispatch, Trace (constructor dispatch) base (text a,text b) modified) ↔
      ErrorPrototype.Constructor a b := by
  rw [ErrorPrototype.constructor_iff]
  constructor
  · intro path
    obtain ⟨left,right⟩ := Prod.mk.inj (unique (path noGetters) (called noGetters)).1
    exact ⟨Values.Datum.text.inj (Objects.Value.primitive.inj left),
      Values.Datum.text.inj (Objects.Value.primitive.inj right)⟩
  · rintro ⟨rfl,rfl⟩; exact called

end JsProof.Test262.ErrorPrototypeComposition
