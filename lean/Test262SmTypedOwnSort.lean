import Test262SmTypedOwnOrder
import ObjectEnumerateFirst

/-!
Sort the fresh string array in place with an omitted comparator. Collect all present keys, use stable UTF-16 order, preserve the object identity and write every sorted slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects ArraySort Enumerate
open ArrayCallback.Dense (buffer start)
variable {S : Type}

def standard (call : Calls S) : ArraySort.Ops S where
  range := ArraySort.Dense.actions call
  comparison _ v := match v with
    | .primitive .undef => some (some byText)
    | _ => none

def request (i : Nat) : Request := ⟨.sort,.object i,.undef⟩

-- Dense collection consults only the indexed operations. Keep the same
-- reads and abrupt paths when the comparison is selected by omission.
theorem collected {a b : ArraySort.Ops S} {p h i xs out n} (gate : a.range = b.range)
    (steps : Visits a p h i xs out n) : Visits b p h i xs out n := by
  cases a
  cases b
  cases gate
  induction steps with
  | done fin => exact .done fin
  | typeError le err => exact .typeError le err
  | thrown le err => exact .thrown le err
  | more le next _ ih => exact .more le next ih

variable {h t : Heap S} {xs ys : List V} {i j : Nat} {factory : Arrays.Factory S}

structure Reordered (call : Calls S) (h : Heap S) (i : Nat) (xs ys : List V) (t : Heap S) :
    Prop where
  ordered : Ordered byText xs ys
  sorted : ArraySort.Executes (standard call) h (request i) (.normal (.object i),t) xs.length
  shape : ArraySort.Dense.Shape t i xs.length
  framed : ArraySort.Dense.Framed h t i
  values : ArraySort.Dense.Filled t i 0 ys

theorem sort_names (call : Calls S) (made : Created factory h xs i t)
    (orderedKeys : Ordered byText xs ys) : ∃ z, Reordered call t i xs ys z := by
  obtain ⟨o,node,form⟩ := made.shape
  have small := made.bounded
  rw [Arrays.literal,List.length_map,ite_eq_left small] at form
  cases form
  change t.node i = some (buffer factory.prototype xs) at node
  let plan := ArraySort.Dense.setup i xs.length byText
  have pre : prepare (standard call) t (request i) = some (.normal plan,t) := by
    have fromDense := ArraySort.Dense.prepared call 0 byText node small
    exact fromDense
  have visits : Visits (standard call) plan t 0 [] (.normal xs,t) xs.length :=
    collected (a:=ArraySort.Dense.ops call 0 byText) rfl (ArraySort.Dense.visit call 0 byText [] node small (start xs))
  obtain ⟨z,writes,done,frame,filled⟩ :=
    ArraySort.Dense.store_all call (ArraySort.Dense.initial node small) orderedKeys.length
  have scriptIs : script plan ys = puts i 0 ys := by
    change puts i 0 ys ++ deletions i ys.length (xs.length-ys.length) = _
    rw [orderedKeys.length,Nat.sub_self]
    exact List.append_nil _
  rw [← scriptIs] at writes
  exact ⟨z,orderedKeys,ArraySort.Executes.ordered pre visits orderedKeys writes,done,frame,filled⟩

end JsProof.Test262.SmTypedOwn
