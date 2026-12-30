import Test262StringSpanCallsInvoke

/-! A lexical argument closes over the initial receiver. Inner
and outer methods can differ. An ordinary data property supplies
valueOf during conversion of the first argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSpanCalls
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (num text)
open StringCalls (Method)
open StringSplitOrder (ops)
open StringSplitOrder (Methods)


open StringSplitOrder (Loaded loaded load)
open StringNestedSpan (method)

def functionPrototype := StringCalls.initial.nodes.length
def base : World := (StringCalls.initial.allocate (proto 0)).2
def fn := GeneratorMeta.fn functionPrototype "" 0

def closure (m : Method) (ms : Methods) (h : World) (v : Text) (a b : Nat) := do
  let (_,t) := h.allocate fn
  let u ← selectMethod m t (text v)
  invoke m ms u (text v) [num a,num b]

def Returned (m : Method) (ms : Methods) (h : World) (v : Text) (a b : Nat)
    (d : Datum) (t : World) :=
  ∃ i u w, h.allocate fn = (i,u) ∧ h.node i = none ∧ u.node i = some fn ∧
    StringCalls.Lookup u m (text v) w ∧ Invoked m ms w (text v) [num a,num b] d t

theorem returned (ok : closure m ms h v a b = some (d,t)) : Returned m ms h v a b d t := by
  unfold closure at ok
  obtain ⟨_,read,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,_,_,rfl,h.allocate_fresh fn,h.node_allocate _,selected read,invoked ran⟩

def nested (m inner : Method) (n : Nat) (v : Text) (a b : Nat) := do
  let (obj,h,ms) ← load base [] (method n)
  let u ← selectMethod m h (text v)
  let (d,t) ← closure inner ms u v a b
  invoke m ms t (text v) [obj,.primitive d]

def Nested (m inner : Method) (n : Nat) (v : Text) (a b : Nat) (out : Datum) (w : World) :=
  ∃ obj h ms u d t,
    Loaded base [] (method n) obj h ms ∧ StringCalls.Lookup h m (text v) u ∧
    Returned inner ms u v a b d t ∧ Invoked m ms t (text v) [obj,.primitive d] out w

theorem nested_sound (ok : nested m k n v a b = some (out,w)) : Nested m k n v a b out w := by
  unfold nested at ok
  obtain ⟨⟨_,_,_⟩,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,inner,outer⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,_,_,_,loaded setup,selected read,returned inner,invoked outer⟩

end JsProof.Test262.StringSpanCalls
