import FlowArrayFromTarget
import FlowClassBoxing
import ObjectArrayFromText

/-! The iterator lookup boxes the string for property traversal.
Both Get and Call retain the original primitive receiver. -/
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

open Objects.Iteration.ArrayFrom.TextSource (input Entry Opened)
open Test262.TypedIntrinsic (dispatch dispatches)
open Values (Text)
variable {realm : Objects.Boxing.Realm S} {port : Port S} {ctor : Objects.Value}
  {symbol : Objects.SymbolId} {x : Text} {i j : ObjectId}

def normal (code : Code (Heap S) (Objects.Completion A)) : Code (Heap S) A :=
  code.bind fun
    | .normal a => .done a
    | _ => .blocked "not a normal completion"

theorem normal_iff {code : Code (Heap S) (Objects.Completion A)} {a : A} :
    Runs machine (normal code) h a t ↔ Runs machine code h (.normal a) t := by
  rw [normal,Runs.bind_iff]
  constructor
  · rintro ⟨answer,u,did,next⟩
    cases answer <;> cases next
    exact did
  · exact fun ran => ⟨.normal a,t,ran,.done⟩

def object (code : Code (Heap S) (Objects.Completion Objects.Value)) :
    Code (Heap S) ObjectId :=
  (normal code).bind fun
    | .object id => .done id
    | _ => .blocked "not an object"

theorem object_iff {code : Code (Heap S) (Objects.Completion Objects.Value)} :
    Runs machine (object code) h i t ↔ Runs machine code h (.normal (.object i)) t := by
  rw [object,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,did,next⟩
    cases v <;> cases next
    exact normal_iff.mp did
  · exact fun ran => ⟨.object i,t,normal_iff.mpr ran,.done⟩

def openText (port : Port S) (ops : Ops S) (realm : Objects.Boxing.Realm S)
    (ctor : Objects.Value) (symbol : Objects.SymbolId) (x : Text) :
    Code (Heap S) (ObjectId × ObjectId) :=
  (normal (ObjectWrapper.wrap realm (input x))).bind fun base =>
    .read fun h =>
      (object (OrdinaryAccess.get (dispatch ops.hooks.call) base (.symbol symbol)
        (input x) h.nodes.length)).bind fun fn =>
        .read fun u => Linear.require (ops.hooks.callable u fn = true) <|
          (normal (port.construct ctor none)).bind fun id =>
          (object (apply ops (.object fn) (input x) [])).bind fun it =>
          .done (id,it)

abbrev boxing (r : Objects.Boxing.Realm S) :=
  Objects.Assign.freshBox r.wrapperPrototype r.remember

theorem open_text_iff (ok : Models port ops) :
    Runs machine (openText port ops realm ctor symbol x) h (i,j) t ↔
      Opened ops (boxing realm) ctor symbol h x ⟨i,j,t⟩ := by
  rw [openText,Runs.bind_iff]
  constructor
  · rintro ⟨base,afterBox,did,more⟩
    rw [normal_iff,Linear.runs_iff,ObjectWrapper.wrap_effect] at did
    rw [Runs.read_iff,Runs.bind_iff] at more
    obtain ⟨fn,u,read,more⟩ := more
    rw [object_iff,OrdinaryAccess.get_iff (dispatches ops.hooks.call) _ _ _ _,
      ← Objects.get_iff] at read
    rw [Runs.read_iff,Linear.require_iff,Runs.bind_iff] at more
    obtain ⟨ready,addr,v,built,more⟩ := more
    rw [normal_iff,Linear.runs_iff,ok.construct] at built
    obtain ⟨it,last,opened,done⟩ := Runs.bind_iff.mp more
    rw [object_iff,Linear.runs_iff,apply_effect,Option.some.injEq] at opened
    cases done
    exact .start did read ready built opened
  · intro ran
    cases ran with
    | start boxed found ready built opened =>
      refine ⟨_,_,normal_iff.mpr (Linear.runs_iff.mpr ((ObjectWrapper.wrap_effect ..).trans boxed)),
        Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨_,_,object_iff.mpr ?_,Runs.read_iff.mpr
          (Linear.require_iff.mpr ⟨ready,Runs.bind_iff.mpr ⟨i,_,
            normal_iff.mpr (Linear.runs_iff.mpr ((ok.construct ..).trans built)),
            Runs.bind_iff.mpr ⟨j,t,object_iff.mpr ?_,.done⟩⟩⟩)⟩)⟩
      · exact (OrdinaryAccess.get_iff (dispatches ops.hooks.call) _ _ _ _).mpr
          (Objects.get_iff.mp found)
      · rw [Linear.runs_iff,apply_effect,opened]

end JsProof.Flow.FromPlan
