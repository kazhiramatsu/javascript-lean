import Test262StringNestedSpanInvocation

/-! Project the intrinsic roots, descriptor of Math.PI and the
ordinary Math object. Evaluate Math.PI after the borrowed method
has been installed and resolved on its new receiver. -/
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


open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpMatchReject (put written)
open StringSplitTagged (mathObject roots)

def ctor := StringSplitTagged.initial.nodes.length
def pi := Objects.Value.primitive RegExpOperand.pi
def realm : World :=
  let h := StringSplitTagged.initial.setNode mathId
    (mathObject.put (key "PI") (.data pi false false false))
  let global := (h.node roots).getD {}
  let t := h.setNode roots (global.put (key "String") (BoxedBrand.link ctor))
  (t.allocate (proto 0 [(key "prototype",.data (.object 13) false false false)])).2

def bindings : List Lookup :=
  [builtinMath,⟨roots,key "String",.object ctor⟩,⟨ctor,key "prototype",.object 13⟩]
def argument : List Lookup := [builtinMath,⟨mathId,key "PI",pi⟩]
def negative (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n).negate)

set_option exponentiation.threshold 4096 in
theorem initial : Resolved realm bindings ∧ Resolved realm argument ∧
    ArraySearch.truncate (Number.ofBits 0x400921fb54442d18) = .natural 3 :=
  ⟨resolved rfl,resolved rfl,rfl⟩

def math (n : Nat) := do
  guard (resolve realm bindings)
  let h ← selectMethod realm (.object 13)
  let t ← put h mathId substring.key substring.value
  let u ← selectMethod t (.object mathId)
  guard (resolve u argument)
  invoke [] u (.object mathId) pi (negative n)

def MathCall (n : Nat) (s : Text) (v : World) :=
  Resolved realm bindings ∧ ∃ h t u,
    StringCalls.Lookup realm substring (.object 13) h ∧
    Set getter h mathId substring.key substring.value (.object mathId) 3 (.normal true,t) ∧
    StringCalls.Lookup t substring (.object mathId) u ∧
    Resolved u argument ∧ Invoked [] u (.object mathId) pi (negative n) s v

theorem math_sound (ok : math n = some (s,v)) : MathCall n s v := by
  unfold math at ok
  obtain ⟨_,original,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,rhs,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,prop,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨resolved (GeneratorMeta.guarded original),_,_,_,selected rhs,written write,
    selected read,resolved (GeneratorMeta.guarded prop),invoked ran⟩

end JsProof.Test262.StringNestedSpan
