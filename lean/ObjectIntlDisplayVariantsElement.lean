import ObjectIntlDisplayVariantsEnumeration

/-!
Dereference the decimal key in an array of object identities. Attach each literal's fields at that index. The index-only projection used for enumeration has the identical first node.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Assign (indexKey)
open Options (field)
open Locales (text)

def elements (xs : Table) : Heap Unit := ⟨xs.map element,()⟩
def view (xs : Table) : Heap Unit := ⟨array xs.length::xs.map element,()⟩

theorem item {xs : Table} {z : Cell} {n : Nat} (mem : z ∈ number n xs) :
    ∃ k, z.2 = n+k ∧ (elements xs).node k = some (element z.1) := by
  induction xs generalizing n with
  | nil => cases mem
  | cons x xs ih =>
    rw [number,List.mem_cons] at mem
    rcases mem with rfl|later
    · exact ⟨0,rfl,rfl⟩
    · obtain ⟨i,eq,found⟩ := ih later
      exact ⟨i+1,by rw [eq,Nat.succ_add,Nat.add_succ],found⟩

theorem here {xs z} (mem : z ∈ number 0 xs) :
    (view xs).node (z.2+1) = some (element z.1) := by
  obtain ⟨k,e,hit⟩ := item mem
  rw [Nat.zero_add] at e
  rw [e]
  exact hit

theorem refCount (n start) : (references start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => rw [references,List.length_cons,ih]

theorem refSlot {n i} (small : i < n) (start) :
    Arrays.slot ((references start n).map some) i = some (.object (start+i+1)) := by
  induction n generalizing i start with
  | zero => cases small
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [references,List.map_cons,Arrays.slot,Nat.add_succ start i,← Nat.succ_add start i]
      exact ih (Nat.lt_of_succ_lt_succ small) _

structure Reads (xs : Table) (z : Cell) (call : Calls Unit) : Prop where
  projection : (view xs).node 0 = (cells xs.length).node 0
  reference : Get call (view xs) 0 (.string (key z.2)) (.object 0) 1
    (.normal (.object (z.2+1)),view xs)
  subtag : Get call (view xs) (z.2+1) (field "subtag") (.object (z.2+1)) 1
    (.normal (text z.1.word),view xs)
  description : Get call (view xs) (z.2+1) (field "description") (.object (z.2+1)) 1
    (.normal (text z.1.label),view xs)

theorem reads {xs z} (bound : xs.length ≤ 10) (mem : z ∈ number 0 xs)
    (call : Calls Unit) : Reads xs z call := by
  have small := limited mem
  rw [Nat.zero_add] at small
  have fits := Nat.le_trans bound (show 10 ≤ Arrays.maxLength from by decide)
  have size : ((references 0 xs.length).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,refCount]
    exact fits
  have pos := refSlot small 0
  rw [Nat.zero_add] at pos
  have elementRead : (array xs.length).own (indexKey z.2) = some (.fresh (.object (z.2+1))) := by
    rw [array,ArrayCallback.Dense.buffer,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le small fits),pos]
    rfl
  exact ⟨rfl,⟨_,.own (o:=array xs.length) rfl elementRead,.data⟩,
    ⟨_,.own (d:=.fresh (text z.1.word)) (here mem) rfl,.data⟩,
    ⟨_,.own (d:=.fresh (text z.1.label)) (here mem) rfl,.data⟩⟩

end JsProof.Objects.Intl.DisplayVariants
