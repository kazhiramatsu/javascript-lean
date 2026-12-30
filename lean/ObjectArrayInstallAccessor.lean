import ObjectArrayIndex
import ObjectArrayDescriptor
import ObjectToDescriptor

/-! An indexed Object.defineProperty on an array first converts the descriptor
object with the real hooks. The target length and attributes are read after
that conversion. On success [[DefineOwnProperty]] changes only the target. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays
open Properties Assign
variable {S : Type}

def installElement (hooks : Hooks S) (fuel : Nat) (h : Heap S)
    (target index source : Nat) : Option (Heap S) := do
  guard (index < maxLength)
  let (.normal d,t) ← convert hooks source fuel h {} order | none
  let o ← t.node target
  let (n,w) ← lengthOf o
  let p ← element o n w (indexKey index) d
  return t.setNode target p

structure Installs (hooks : Hooks S) (fuel : Nat) (h : Heap S)
    (target index source : Nat) (out : Heap S) : Prop where
  key : (indexKey index).arrayIndex = some index
  completed : ∃ d t o n w p,
    Converts hooks source fuel h {} order (.normal d,t) ∧
    t.node target = some o ∧ lengthOf o = some (n,w) ∧
    Element o n w (indexKey index) d p ∧
    out = t.setNode target p ∧ out.node target = some p ∧
    (∀ j, j ≠ target → out.node j = t.node j) ∧ out.extra = t.extra

theorem installed_element {hooks : Hooks S} {h out : Heap S}
    (ok : installElement hooks fuel h target index source = some out) :
    Installs hooks fuel h target index source out := by
  rw [installElement] at ok
  obtain ⟨_,pass,rest⟩ := bind_some_iff.mp ok
  obtain ⟨r,seen,tail⟩ := bind_some_iff.mp rest
  split at tail
  next d t =>
    obtain ⟨o,node,tail⟩ := bind_some_iff.mp tail
    obtain ⟨⟨n,w⟩,len,tail⟩ := bind_some_iff.mp tail
    obtain ⟨p,step,endEq⟩ := bind_some_iff.mp tail
    cases endEq
    have small : index < maxLength := by unfold guard at pass; split at pass <;> first | assumption | cases pass
    exact ⟨indexKey_parses small,
      d,t,o,n,w,p,convert_iff.mp seen,node,len,element_iff.mp step,rfl,
      Heap.node_setNode node p,fun _ ne => Heap.node_setNode_other t ne p,rfl⟩
  next => cases tail

end JsProof.Objects.Arrays
