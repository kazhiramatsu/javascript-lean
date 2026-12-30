import ObjectIntlDatePlainArray

/-!
Two distinct dense arrays, including independent identities for their part records. Preserve the range source field on each range record and the absence of this field on ordinary single-value records. All four observations use ordinary property lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open DatePlain (Entry ids text)
open Values (Text)
open Options (field ascii)
open ArrayJoin (item)
open Assign (indexKey lengthKey)

inductive Source where
  | shared | startRange | endRange
  deriving Repr
def Source.text : Source → Text
  | .shared => ascii "shared"
  | .startRange => ascii "startRange"
  | .endRange => ascii "endRange"

structure Row where
  part : Entry
  source : Source
  deriving Repr

def record (range : Bool) (x : Row) : Object :=
  if range then (DatePlain.record x.part).put (field "source") (.fresh (text x.source.text))
  else DatePlain.record x.part

def references (xs : List Row) (base : Nat) := ids base (xs.map Row.part)
def array (xs : List Row) (base : Nat) := ArrayJoin.Dense.array id (references xs base)
def pair (xs : List Row) (other : Bool) : Heap Unit :=
  ⟨array xs 2 :: array xs (2+xs.length) ::
    ((xs.map (record true)) ++ (xs.map (record other))),()⟩

def inspect (h : Heap Unit) (i : Nat) (k : Key) (v : Value) :=
  ∀ call, Get call h i k (.object i) 1 (.normal v,h)

variable {xs : List Row} {e : Row} {i : Nat}

theorem offset {f : Row → Object} (present : item xs i = some e) (tail : List Object) :
    (Heap.mk ((xs.map f) ++ tail) ()).node i = some (f e) := by
  induction xs generalizing i with
  | nil => cases present
  | cons v vs ih =>
    cases i with
    | zero => cases present; rfl
    | succ k => exact ih present

theorem skip (lead tail : List Object) (i : Nat) :
    (Heap.mk (lead ++ tail) ()).node (lead.length+i) = (Heap.mk tail ()).node i := by
  induction lead with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons o xs ih => rw [List.length_cons,Nat.succ_add];exact ih

theorem rows (member : item xs i = some e) (other : Bool) :
    (pair xs other).node (2+i) = some (record true e) ∧
      (pair xs other).node (2+xs.length+i) = some (record other e) := by
  rw [Nat.add_assoc,Nat.succ_add 1 i,Nat.succ_add 0 i,Nat.zero_add,
    Nat.succ_add 1 (xs.length+i),Nat.succ_add 0 (xs.length+i),Nat.zero_add]
  refine ⟨offset member _,?_⟩
  have second := offset (f:=record other) member []
  rw [List.append_nil] at second
  have shift := skip (xs.map (record true)) (xs.map (record other)) i
  rw [List.length_map] at shift
  exact shift.trans second

theorem atIndex (member : item xs i = some e) (base : Nat) :
    item (references xs base) i = some (.object (base+i)) := by
  apply DatePlain.position (e:=e.part)
  induction xs generalizing i with
  | nil => cases member
  | cons x xs ih =>
    cases i with
    | zero => cases member; rfl
    | succ i => exact ih member

theorem referenceLength (xs : List Row) (base : Nat) : (references xs base).length = xs.length := by
  rw [references,DatePlain.length,List.length_map]

def visible (range : Bool) (h : Heap Unit) (j : Nat) (e : Row) :=
  inspect h j (field "type") (text e.part.key.text) ∧ inspect h j (field "value") (text e.part.text) ∧
  (if range then inspect h j (field "source") (text e.source.text)
   else (record false e).own (field "source") = none)

theorem fields {h : Heap Unit} {j range} (node : h.node j = some (record range e)) :
    visible range h j e := by
  cases range
  · exact ⟨fun _ => ⟨_,.own node rfl,.data⟩,fun _ => ⟨_,.own node rfl,.data⟩,rfl⟩
  · exact ⟨fun _ => ⟨_,.own node rfl,.data⟩,fun _ => ⟨_,.own node rfl,.data⟩,
      fun _ => ⟨_,.own node rfl,.data⟩⟩

structure Step (xs : List Row) (other : Bool) (i : Nat) (e : Row) : Prop where
  actual : inspect (pair xs other) 0 (indexKey i) (.object (2+i))
  expected : inspect (pair xs other) 1 (indexKey i) (.object (2+xs.length+i))
  separate : 2+i ≠ 2+xs.length+i
  compareActual : visible true (pair xs other) (2+i) e
  compareExpected : visible other (pair xs other) (2+xs.length+i) e

theorem step (bound : xs.length ≤ Arrays.maxLength) (member : item xs i = some e) (other) :
    Step xs other i e := by
  have a := atIndex member 2
  have b := atIndex member (2+xs.length)
  have small : ∀ base, (references xs base).length ≤ Arrays.maxLength := fun base =>
    Nat.le_trans (Nat.le_of_eq (referenceLength _ _)) bound
  have pos := (ArrayJoin.Dense.slot id a).1
  rw [referenceLength] at pos
  have lt : 2+i < 2+xs.length+i := Nat.add_lt_add_right
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.lt_of_le_of_lt (Nat.zero_le i) pos) 2)) i
  have left : (pair xs other).node 0 = some (array xs 2) := rfl
  have right : (pair xs other).node 1 = some (array xs (2+xs.length)) := rfl
  exact ⟨fun _ => ⟨_,.own left (ArrayJoin.Dense.property id (small _) a),.data⟩,
    fun _ => ⟨_,.own right (ArrayJoin.Dense.property id (small _) b),.data⟩,Nat.ne_of_lt lt,
    fields (rows member other).1,fields (rows member other).2⟩

end JsProof.Objects.Intl.DateFraction
