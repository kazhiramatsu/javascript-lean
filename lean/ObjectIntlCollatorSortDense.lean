import ObjectIntlCollatorSortRank
import ObjectArraySortDenseRun

/-!
Lift the dense Array.prototype.sort simulation to any dense mutable view. Each
sort leaves a valid view for the next iteration without reconstructing the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open ArraySort ArraySort.Dense
open Assign (indexKey lengthKey)
open Arrays (maxLength)
open ArrayCallback.Dense (buffer Suffix data start)

variable {S : Type} {h t : Heap S} {i k : Nat}
  {proto : Option ObjectId} {xs ys : List Value}

structure View (h : Heap S) (i : ObjectId) (xs : List Value) : Prop where
  shape : Shape h i xs.length
  items : Filled h i 0 xs

theorem inBounds {j : Nat} {x : Value} (hit : Arrays.slot (xs.map some) j = some x) :
    j < xs.length := by
  induction xs generalizing j with
  | nil => cases j <;> cases hit
  | cons y xs ih =>
    cases j with
    | zero => exact Nat.succ_pos _
    | succ k => exact Nat.succ_lt_succ (ih hit)

theorem bufferView (node : h.node i = some (buffer proto xs)) (small : xs.length ≤ maxLength) :
    View h i xs := by
  refine ⟨initial node small,?_⟩
  intro k v hit
  have fits : (xs.map some).length ≤ maxLength := by rw [List.length_map];exact small
  rw [Nat.zero_add,field,node,Option.bind_some]
  rw [buffer,Arrays.build_slot _ _ fits (Nat.lt_of_lt_of_le (inBounds hit) small),hit]
  rfl

theorem View.keep (v : View h i xs) (kept : t.node i = h.node i) : View t i xs := by
  obtain ⟨o,node,len,cells⟩ := v.shape.2
  refine ⟨⟨v.shape.1,o,kept.trans node,len,cells⟩,?_⟩
  intro k x hit
  rw [field,kept]
  exact v.items k x hit

theorem View.cell {x : Value} (v : View h i xs) (hit : Arrays.slot (xs.map some) k = some x) :
    ∃ o, h.node i = some o ∧ o.own (indexKey k) = some (.fresh x) := by
  obtain ⟨o,node,_⟩ := v.shape.2
  have e := v.items k x hit
  rw [Nat.zero_add,field,node] at e
  exact ⟨o,node,e⟩

theorem prepared (call : Calls S) (fn : ObjectId) (key : Keyer)
    (view : View h i xs) :
    prepare (ops call fn key) h (request i fn) =
      some (.normal (setup i xs.length key),h) := by
  have cmp : (ops call fn key).comparison h (request i fn).comparator = some (some key) := by
    change (if Value.object fn = .object fn then some (some key) else none) = _
    rw [ite_eq_left rfl]
  have bound := view.shape.1
  obtain ⟨o,node,len,_⟩ := view.shape.2
  have got := (data call node (key:=lengthKey) (x:=ArrayCallback.indexValue xs.length)
    (w:=true) (e:=false) (c:=false) len).2
  have size : ArrayEdit.measure (ops call fn key).range.edit h i =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := by
    rw [ArrayEdit.measure]
    change ((ArrayCallback.Dense.base call).get h i lengthKey).bind _ = _
    rw [got]
    rfl
  rw [captured cmp (i:=i) (t:=h) rfl size,ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  rfl

theorem visit (call : Calls S) (fn : ObjectId) (key : Keyer) (acc : List Value)
    (view : View h i xs)
    (remaining : Suffix xs k ys) :
    Visits (ops call fn key) (setup i xs.length key) h k acc (.normal (acc ++ ys),h) ys.length := by
  induction ys generalizing k acc with
  | nil =>
    rw [List.append_nil]
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq remaining.1.symm))
  | cons x ys ih =>
    obtain ⟨within,hit,more⟩ := remaining.next
    obtain ⟨o,node,cell⟩ := view.cell hit
    obtain ⟨yes,read⟩ := data call node cell
    have tail := ih (acc ++ [x]) more
    rw [List.append_assoc,List.singleton_append] at tail
    exact .more within (reads_present rfl yes read) tail

theorem execute (call : Calls S) (fn : ObjectId) {key : Keyer}
    (view : View h i xs)
    (chosen : Ordered key xs ys) :
    ∃ t, Executes (ops call fn key) h (request i fn) (.normal (.object i),t) xs.length ∧
      View t i ys ∧ Framed h t i := by
  have pre := prepared call fn key view
  have reads := visit call fn key [] view (start xs)
  obtain ⟨t,writes,done,frame,values⟩ := store_all call view.shape chosen.length
  have scriptIs : script (setup i xs.length key) ys = puts i 0 ys := by
    change puts i 0 ys ++ deletions i ys.length (xs.length-ys.length) = _
    rw [chosen.length,Nat.sub_self]
    exact List.append_nil _
  rw [← scriptIs] at writes
  have all := Executes.ordered pre reads chosen writes
  refine ⟨t,all,⟨?_,values⟩,frame⟩
  rw [chosen.length]
  exact done

end JsProof.Objects.Intl.CollatorSort
