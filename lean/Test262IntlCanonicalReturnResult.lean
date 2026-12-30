import Test262IntlCanonicalData
import ObjectLineage

/-!
The literal passed to the intrinsic remains live. A separate literal
can have identical elements but a different identity. The result uses
the intrinsic Array prototype, even if its push property was changed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open Intl.Canonical (output collect Tags Created plain normal)
open Intl.Locales (text)
open Intl.Options (field)
open ArrayCallback (indexValue)

abbrev Memory := Heap Unit
def prototype : Object := ((Arrays.build (some 0) 0 []).put (field "constructor")
  (.data (.object 3) true false true)).put (field "push") (.data (.object 4) true false true)
def initial : Memory :=
  ⟨[({} : Object).put (field "hasOwnProperty") (.data (.object 6) true false true),
    prototype,{prototype:=some 0},{},{},{},{}],()⟩

def insert (h : Memory) (xs : Tags) := (h.allocate (output 1 xs)).2

structure Returned (h : Memory) (id : ObjectId) (xs ys : Tags) : Prop where
  input : h.node id = some (output 1 xs)
  selected : Intl.Canonical.Selected [] xs ys
  created : Created 1 h ys
  runs : ∀ call strings self,
    Intl.Canonical.run (plain call strings 1 2) h self (.object id) = some (normal 1 h ys)
  source : (insert h ys).node id = some (output 1 xs)

theorem returned {h id xs ys} (node : Heap.node (S:=Unit) h id = some (output 1 xs))
    (valid : IntlCanonical.valid (.array xs) ys = true) : Returned h id xs ys := by
  rw [IntlCanonical.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq] at valid
  refine ⟨node,Intl.Canonical.selected valid.2,Intl.Canonical.created _ _ valid.1.2,?_,
    Heap.allocate_preserves node _⟩
  intro call strings self
  exact (Intl.Canonical.success (Intl.Canonical.dense (raw:=xs) (proto:=some 1)
    call strings node valid.1.1 valid.2) valid.1.2).2 self

def input (a b : Text) := insert (insert initial [a]) [b]
def finalHeap (a b x : Text) := insert (input a b) [x]

structure Fresh (a b x : Text) : Prop where
  given : Returned (input a b) 8 [b] [x]
  localArray : (finalHeap a b x).node 7 = some (output 1 [a])
  separate : (input a b).nodes.length ≠ 7 ∧ (input a b).nodes.length ≠ 8
  parent : ∀ realm, Lineage.objectGet realm (finalHeap a b x) (.object 9) =
    some (.normal (.object 1),finalHeap a b x)
  constructorRead : ∀ call, Get call (finalHeap a b x) 9 (field "constructor") (.object 9) 2
    (.normal (.object 3),finalHeap a b x)
  inherited : ∀ call, Get call (finalHeap a b x) 9 (field "hasOwnProperty") (.object 9) 3
    (.normal (.object 6),finalHeap a b x)
  length : ∀ call, Get call (finalHeap a b x) 9 Assign.lengthKey (.object 9) 1
    (.normal (indexValue 1),finalHeap a b x)
  own : (output 1 [x]).own (field "0") = some (.fresh (text x))
  value : ∀ call, Get call (finalHeap a b x) 9 (Assign.indexKey 0) (.object 9) 1
    (.normal (text x),finalHeap a b x)

theorem fresh {a b x} (ok : IntlCanonical.valid (.array [b]) [x] = true) : Fresh a b x := by
  have r : Returned (input a b) 8 [b] [x] := returned rfl ok
  have idx := r.created.indexed 0 (text x) (by change 0 < 1; decide) rfl
  refine ⟨r,rfl,⟨by change 9 ≠ 7; decide,by change 9 ≠ 8; decide⟩,?_,?_,?_,
    r.created.length,idx.1,idx.2⟩
  · intro realm
    rw [Lineage.object_agrees]
    rfl
  · intro call
    exact get_iff.mpr rfl
  · intro call
    exact get_iff.mpr rfl

def altered := prototype.put (field "push") (.data (.object 5) true false true)
def poisoned := initial.setNode 1 altered
def trigger : Calls Unit := fun i _ _ h =>
  if i = 5 then (.throwValue (indexValue 42),h) else (.typeError,h)

structure Poison (a x : Text) : Prop where
  stored : ∀ call, Set call initial 1 (field "push") (.object 5) (.object 1) 1
    (.normal true,poisoned)
  wouldThrow : ∀ self args h, trigger 5 self args h = (.throwValue (indexValue 42),h)
  inherited : ∀ call, Get call (insert poisoned [a]) 7 (field "push") (.object 7) 2
    (.normal (.object 5),insert poisoned [a])
  allocated : Returned (insert poisoned [a]) 7 [a] [x]
  expected : Arrays.literal (some 1) [some (text x)] = some (output 1 [x])

theorem poison {a x} (ok : IntlCanonical.valid (.array [a]) [x] = true) : Poison a x := by
  exact ⟨fun _ => set_iff.mpr rfl,fun _ _ _ => rfl,fun _ => get_iff.mpr rfl,returned rfl ok,rfl⟩

end JsProof.Test262.IntlCanonicalReturn
