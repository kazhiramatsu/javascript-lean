import Test262StackGetterRealm
import ObjectProxyDispatch

/-!
Calling the accessor on a proxy is a direct slot check. Reading p.stack instead selects a proxy trap and forwards Reflect.get with the original receiver. The same lookup using the target as receiver would have produced a string. Trace the counter cell over the actual heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGetter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

namespace Trap
def plain : Object := {prototype := some 0}
def push (h : Store) (o : Object) := (place h false o).2
def freshError (h : Store) (s : Text) := (place h true (object .error s)).2
def withFirst (a : Text) := push (push (freshError start a) plain) {}
def counter := varKey "stackTrapCalls"
def cell (n : Nat) := plain.put counter (.fresh (.primitive (.number (.ofNat n))))
def beforeSecond (a : Text) := push (withFirst a) (cell 0)
def countAt := start.nodes.length+3
def target := countAt+1
def method := target+1
def handler := method+1
def proxy := handler+1
def handlerBody := plain.put (varKey "get") (.fresh (.object method))
def second (a b : Text) := push (push (push (freshError (beforeSecond a) b) {prototype := some 1})
    handlerBody) {}
def tick (h : Store) := h.setNode countAt (cell 1)
def final (a b : Text) := push (push (push (tick (second a b)) plain) plain) {}

/-- The one installed get trap increments the projected lexical cell
before the reflected read. Poisoned alternatives cannot produce a
normal completion. An unavailable forwarding step is also disjoint from
the only accepted result. -/
def hooks (render : Render) : Proxies.Hooks (List ObjectId) :=
  { Proxies.inert with
    link := fun _ i => if i = proxy then .live target handler else .ordinary
    lookup := fun h id op =>
      if id = handler ∧ op = .read then (.normal (some method),h) else (.throwValue (.symbol 20),h)
    read := fun h id owner base field receiver =>
      if id = method ∧ owner = handler ∧ field = key then
        (Objects.get (callbacks render) (tick h) base field receiver 2).getD (.throwValue (.symbol 21),h)
      else (.throwValue (.symbol 20),h) }

theorem forwarded (r : Render) (a b : Text) :
    let h := second a b
    let t := tick h
    Get unused h handler (varKey "get") (.object handler) 1 (.normal (.object method),h) ∧
    Set unused h countAt counter (.primitive (.number (.ofNat 1))) (.object countAt) 1
      (.normal true,t) ∧
    Get (callbacks r) t target key (.object proxy) 2 (.normal .undef,t) ∧
    Get (callbacks r) t target key (.object target) 2 (.normal (text (r t target)),t) :=
  ⟨get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem trapped (r : Render) (a b : Text) :
    let h := second a b
    let t := tick h
    Proxies.get (hooks r) (callbacks r) h proxy key (.object proxy) = some (.normal .undef,t) ∧
    Get unused h countAt counter (.object countAt) 1 (.normal (.primitive (.number .posZero)),h) ∧
    Get unused t countAt counter (.object countAt) 1 (.normal (.primitive (.number (.ofNat 1))),t) := by
  let h := second a b
  let t := tick h
  have link : (hooks r).link h proxy = .live target handler := rfl
  have via : (hooks r).lookup h handler .read = (.normal (some method),h) := rfl
  have got : (hooks r).read h method handler target key (.object proxy) = (.normal .undef,t) := rfl
  have slot : t.node target = some (object .error b) := rfl
  exact ⟨Proxies.read_normal link rfl via got slot _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def Checked (a b : Text) :=
  let h := withFirst a
  let m := second a b
  let f := final a b
  (∀ r, getStack r h (.object (start.nodes.length+2)) = (.normal .undef,h)) ∧
    isError h (.object start.nodes.length) = true ∧
    (∀ r, Proxies.get (hooks r) (callbacks r) m proxy key (.object proxy) =
      some (.normal .undef,tick m)) ∧
    (tick m).node countAt = some (cell 1) ∧
    f.node countAt = some (cell 1) ∧
    (∀ r, getStack r f (.object (proxy+3)) = (.normal .undef,f))

theorem ticked (a b : Text) :
    (tick (second a b)).node countAt = some (cell 1) :=
  Heap.node_setNode (show (second a b).node countAt = some (cell 0) from rfl) _

theorem checked (a b : Text) : Checked a b := by
  have n := ticked a b
  have first := ErrorIdentity.place_preserves false plain n
  have kept := ErrorIdentity.place_preserves false {} (ErrorIdentity.place_preserves false plain first)
  exact ⟨fun _ => rfl,rfl,fun r => (trapped r a b).1,n,kept,fun _ => rfl⟩

end Trap

end JsProof.Test262.StackGetter
