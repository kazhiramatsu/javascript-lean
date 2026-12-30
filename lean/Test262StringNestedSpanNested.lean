import Test262StringNestedSpanInvocation

/-! The anonymous function captures one immutable primitive. It
receives no arguments and neither its this value nor the arguments
object is observed. The outer coercions occur only after it returns. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNestedSpan
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (substring mathId num text builtinMath ops)
open StringSplitOrder (Methods)


open StringSplitOrder (Source Loaded loaded load)

def method (n : Nat) := Source.object [(Conversion.valueOfKey,.give (.number (.ofNat n)))]

def functionPrototype := StringSplitTagged.initial.nodes.length
def base : World := (StringSplitTagged.initial.allocate (proto 0)).2
def fn := GeneratorMeta.fn functionPrototype "" 0

def closure (ms : Methods) (h : World) (v : Text) (a b : Nat) := do
  let (_,t) := h.allocate fn
  let u ← selectMethod t (text v)
  invoke ms u (text v) (num a) (num b)

def Returned (ms : Methods) (h : World) (v : Text) (a b : Nat) (s : Text) (t : World) :=
  ∃ i u w, h.allocate fn = (i,u) ∧ h.node i = none ∧ u.node i = some fn ∧
    StringCalls.Lookup u substring (text v) w ∧
    Invoked ms w (text v) (num a) (num b) s t

theorem returned (ok : closure ms h v a b = some (s,t)) : Returned ms h v a b s t := by
  unfold closure at ok
  obtain ⟨_,read,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,_,_,rfl,h.allocate_fresh fn,h.node_allocate _,selected read,invoked ran⟩

def nested (n : Nat) (v : Text) (a b : Nat) := do
  let (obj,h,ms) ← load base [] (method n)
  let u ← selectMethod h (text v)
  let (s,t) ← closure ms u v a b
  invoke ms t (text v) obj (text s)

def Nested (n : Nat) (v : Text) (a b : Nat) (out : Text) (w : World) :=
  ∃ obj h ms u s t,
    Loaded base [] (method n) obj h ms ∧ StringCalls.Lookup h substring (text v) u ∧
    Returned ms u v a b s t ∧ Invoked ms t (text v) obj (text s) out w

theorem nested_sound (ok : nested n v a b = some (out,w)) : Nested n v a b out w := by
  unfold nested at ok
  obtain ⟨⟨_,_,_⟩,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,inner,outer⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,_,_,_,loaded setup,selected read,returned inner,invoked outer⟩

end JsProof.Test262.StringNestedSpan
