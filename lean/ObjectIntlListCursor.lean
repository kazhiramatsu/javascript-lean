import ObjectIntlListUser

/-!
Reveal the order of reads for this.i >= this.array.length and of
evaluation for this.array[this.i++]. The receiver for the first update
is the iterator and the receiver for the subsequent Get is its array.
The supplied increment law ties the small-counter transition to numeric
addition and ToPropertyKey.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList.User
open Values (Text Number)
open Assign (lengthKey indexKey)
open ArrayJoin (item)
variable {xs : Items} {i : Nat} {h : Memory}

def Seen (h : Memory) (n : ObjectId) (k : Key) (v : Value) :=
  ∀ invoke, Get invoke h n k (.object n) 1 (.normal v,h)

structure Guard (xs : Items) (i : Nat) (h : Memory) (halt : Bool) : Prop where
  first : Seen h 6 countKey (number i)
  object : Seen h 6 sourceKey (.object 5)
  size : Seen h 5 lengthKey (number xs.length)
  decision : (Number.ofNat i).ge (.ofNat xs.length) = halt

theorem Cursor.test (c : Cursor xs i h) (bound : i ≤ xs.length) :
    Guard xs i h (decide (i ≥ xs.length)) := by
  have limit := Nat.le_trans c.small (by decide : 8 ≤ 2^53)
  refine ⟨?_,?_,?_,Number.natural_ge (Nat.le_trans bound limit) limit⟩
  · exact fun _ => ⟨some ⟨6,.fresh (number i)⟩,.own c.active rfl,.data⟩
  · exact fun _ => ⟨some ⟨6,.fresh (.object 5)⟩,.own c.active rfl,.data⟩
  · exact fun _ => ⟨some ⟨5,Arrays.lengthDesc xs.length true⟩,.own c.buffer rfl,.data⟩

structure Access (increment : Nat → Prop) (i : Nat) (h : Memory) (s : Text) : Prop where
  source : Seen h 6 sourceKey (.object 5)
  old : Seen h 6 countKey (number i)
  plus : increment i
  update : ∀ invoke, Set invoke h 6 countKey (number (i+1)) (.object 6) 1
    (.normal true,changed h i)
  yielded : Seen (changed h i) 5 (indexKey i) (text s)

theorem Cursor.postfixRead {s : Text} {increment : Nat → Prop}
    (c : Cursor xs i h) (hit : item xs i = some s) (plus : increment i) :
    Access increment i h s := by
  obtain ⟨bound,slot⟩ := ArrayJoin.Dense.slot text hit
  have guard := c.test (Nat.le_of_lt bound)
  refine ⟨guard.object,guard.first,plus,?_,?_⟩
  · have own : (box i).own countKey = some (.fresh (number i)) := rfl
    exact fun _ => ⟨_,.own c.active own,.data (.replace c.active own)⟩
  · have written : (changed h i).node 5 = some (source xs) :=
      (Heap.node_setNode_other h (by decide : 5 ≠ 6) _).trans c.buffer
    have idx : i < Arrays.maxLength :=
      Nat.lt_of_lt_of_le bound (Nat.le_trans c.small (by decide))
    have small : (xs.map (fun x => some (text x))).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact Nat.le_trans c.small (by decide)
    have found : (source xs).own (indexKey i) = some (.fresh (text s)) := by
      rw [source,Arrays.build_slot _ _ small idx,slot];rfl
    exact fun _ => ⟨_,.own written found,.data⟩

end JsProof.Objects.Intl.StringList.User
