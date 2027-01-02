import FlowClassLinearScope
import FlowClassCommandGuard
import ObjectStringCallbackPush

/-! A one-element push first updates the indexed property, then assigns the final length. Both writes affect the selected object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallbackPush
open Objects
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (maxLength lengthDesc)
open Linear (Code machine effect fetch)
open Linear.Commands (receipt)
variable {S : Type} {h t : Heap S} {i : ObjectId} {n : Nat} {v : Objects.Value}

def store (i : ObjectId) (n : Nat) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    if n < maxLength ∧ o.own lengthKey = some (lengthDesc n true) ∧
        o.own (indexKey n) = none ∧ o.extensible = true then
      let (ok,p) := Arrays.writeElement o n true (indexKey n) v
      if ok then
        .write (h.setNode i p) <| .read fun t =>
          .write (t.setNode i (Arrays.withLength p (n+1) true)) (.done ())
      else .blocked "indexed write failed"
    else .blocked "callback log is not a writable dense array"

theorem double_write (h : Heap S) (i p q) :
    (h.setNode i p).setNode i q = h.setNode i q := by
  rw [Heap.setNode,Heap.setNode,Heap.setNode,List.set_set]

theorem effect_push (h : Heap S) (i n v) :
    effect (store i n v) h =
      (do
        let o ← h.node i
        let p ← Strings.CallbackLog.push o n v
        return h.setNode i p).map receipt := by
  rw [store,effect,Linear.lookup]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Strings.CallbackLog.push]
    by_cases ready : n < maxLength ∧ o.own lengthKey = some (lengthDesc n true) ∧
        o.own (indexKey n) = none ∧ o.extensible = true
    · rw [ite_eq_left ready,ite_eq_left ready]
      rcases Arrays.writeElement o n true (indexKey n) v with ⟨_|_,p⟩
      · rfl
      dsimp only
      rw [ite_eq_left rfl,effect,effect,effect,double_write]
      rfl
    rw [ite_eq_right ready,ite_eq_right ready]
    rfl

end JsProof.Flow.CallbackPush
