import ObjectArraySortDenseStore

/-!
Simulation of all scan and write steps for Array.prototype.sort
on an ordinary dense array, for any pure keyer that certifies a result.
A trace is constructed for every length. No interpreter cutoff is used.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Dense
open Values

open Assign (indexKey lengthKey)
open Arrays (maxLength)
open ArrayCallback.Dense (buffer Suffix data start)

variable {S : Type} {h : Heap S} {i k : Nat}
  {proto : Option ObjectId} {xs ys : List Value}

def ops (call : Calls S) (fn : ObjectId) (key : Keyer) : Ops S where
  range := actions call
  comparison _ v := if v = .object fn then some (some key) else none

def request (i fn : Nat) : Request := ⟨.sort,.object i,.object fn⟩
def setup (i n : Nat) (key : Keyer) : Plan := ⟨.sort,i,i,n,key⟩

theorem prepared (call : Calls S) (fn : ObjectId) (key : Keyer)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ maxLength) :
    prepare (ops call fn key) h (request i fn) =
      some (.normal (setup i xs.length key),h) := by
  have cmp : (ops call fn key).comparison h (request i fn).comparator = some (some key) := by
    change (if Value.object fn = .object fn then some (some key) else none) = _
    rw [ite_eq_left rfl]
  have got := (data call node (key:=lengthKey) (x:=ArrayCallback.indexValue xs.length)
    (w:=true) (e:=false) (c:=false) rfl).2
  have size : ArrayEdit.measure (ops call fn key).range.edit h i =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := by
    rw [ArrayEdit.measure]
    change ((ArrayCallback.Dense.base call).get h i lengthKey).bind _ = _
    rw [got]
    rfl
  rw [captured cmp (i:=i) (t:=h) rfl size,ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  rfl

theorem visit (call : Calls S) (fn : ObjectId) (key : Keyer) (acc : List Value)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ maxLength)
    (remaining : Suffix xs k ys) :
    Visits (ops call fn key) (setup i xs.length key) h k acc (.normal (acc ++ ys),h) ys.length := by
  induction ys generalizing k acc with
  | nil =>
    rw [List.append_nil]
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq remaining.1.symm))
  | cons x ys ih =>
    obtain ⟨within,hit,more⟩ := remaining.next
    have fits : (xs.map some).length ≤ maxLength := by rw [List.length_map];exact bound
    have cell : (buffer proto xs).own (indexKey k) = some (.fresh x) := by
      rw [buffer,Arrays.build_slot _ _ fits (Nat.lt_of_lt_of_le within bound),hit];rfl
    obtain ⟨yes,read⟩ := data call node cell
    have tail := ih (acc ++ [x]) more
    rw [List.append_assoc,List.singleton_append] at tail
    exact .more within (reads_present rfl yes read) tail

theorem execute (call : Calls S) (fn : ObjectId) {key : Keyer}
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ maxLength)
    (chosen : Ordered key xs ys) :
    ∃ t, Executes (ops call fn key) h (request i fn) (.normal (.object i),t) xs.length ∧
      Shape t i xs.length ∧ Framed h t i ∧ Filled t i 0 ys := by
  have pre := prepared call fn key node bound
  have reads := visit call fn key [] node bound (start xs)
  obtain ⟨t,writes,done,frame,values⟩ := store_all call (initial node bound) chosen.length
  have scriptIs : script (setup i xs.length key) ys = puts i 0 ys := by
    change puts i 0 ys ++ deletions i ys.length (xs.length-ys.length) = _
    rw [chosen.length,Nat.sub_self]
    exact List.append_nil _
  rw [← scriptIs] at writes
  have all := Executes.ordered pre reads chosen writes
  exact ⟨t,all,done,frame,values⟩

end JsProof.Objects.ArraySort.Dense
