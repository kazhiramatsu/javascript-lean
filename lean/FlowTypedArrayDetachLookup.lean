import FlowTypedArrayFactoryDetach
import FlowTypedArrayBrandEntry
import Test262TypedArrayDetach

/-!
Dispatch reads from the projected receiver, with the ordinary-object
prototype chain, getter receiver and callback fallback. A method must
resolve to the entry whose object was obtained from the read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayDetachComposition
open Objects TypedArrays Flow.Linear TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayDetach
open TypedArrayInstances (Getter)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (build build_iff followed required detachView release)
variable {l : Layout} {name : String} {args : Arguments} {why : Reason}
  {fb : Calls Unit} {route : Route} {probe : TypedArrayDetach.Probe}
  {e : Element} {f : Factory} {pr : TypedArrayDetach.Program} {strict : Bool}


open TypedArrayProperties (propertyKey)

def readAt (cb : Calls Unit) (e : Element) (side : Side) (key : Member)
    (receiver : V) (fuel : Nat) : Code Unit V :=
  fetch (Objects.get cb (projection e side key) (address side e) (propertyKey key) receiver fuel)
    fun result => match result.1 with
      | .normal value => .done value
      | _ => .blocked "abrupt property read"

theorem found {side : Side} {key : Member} {receiver value : V} {fuel : Nat}
    (ok : Get fb (projection e side key) (address side e) (propertyKey key) receiver fuel
      (.normal value,projection e side key)) :
    effect (readAt fb e side key receiver fuel) () = some (value,()) := by
  rw [readAt,get_iff.mp ok]
  rfl

def getValue (fb : Calls Unit) (l : Layout) (g : Getter) : Code Unit V :=
  readAt (TypedArrayInstances.dispatch (l.store .detached) fb) l.kind .prototype g.key target 2

theorem get_eq (fb : Calls Unit) (l : Layout) (g : Getter) :
    effect (getValue fb l g) () = some (returned l.kind g,()) :=
  found (readValue l g fb)

def lookupMember (fb : Calls Unit) (l : Layout) (name : String) : Code Unit Entry :=
  (readAt fb l.kind .prototype (.named name) target 2).bind fun value =>
    fetch (resolve .prototype name) fun entry =>
      Flow.Linear.require (value = .object entry.id) (.done entry)

theorem lookup_eq (fb : Calls Unit) (l : Layout) (name : String) :
    effect (lookupMember fb l name) () = (resolve .prototype name).map fun e => (e,()) := by
  rw [lookupMember,Flow.Linear.sequence]
  cases hit : resolve .prototype name with
  | none =>
    cases effect (readAt fb l.kind .prototype (.named name) target 2) () <;> rfl
  | some entry =>
    rw [found ((inherited_method hit l .detached []).1 fb)]
    dsimp only [Bind.bind,Option.bind,fetch]
    rw [Flow.Linear.require,ite_eq_left rfl]
    rfl

theorem resolves {entry : Entry} :
    Trace (lookupMember fb l name) () entry () ↔ resolve .prototype name = some entry := by
  rw [Trace,trace_iff,lookup_eq]
  cases resolve .prototype name with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some u =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

end JsProof.Test262.TypedArrayDetachComposition
