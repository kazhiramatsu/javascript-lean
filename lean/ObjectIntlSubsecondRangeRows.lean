import ObjectIntlDateFractionZip
import ObjectIntlNumberSpanArrays

/-!
Ordinary access to range records with arbitrary type strings.
Reuse the zip generator's dense array indices and assign disjoint
records to the yielded references. Preserve the exact source field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond.Range
open NumberSpan (Item refs textValue)
open DateFraction (inspect)
open ArrayJoin (item)
open Options (field)

def row (p : Item) := { NumberSpan.entry p with prototype := none }

def dense (xs : List Item) (k : Nat) := ArrayJoin.Dense.array id (refs k xs)
def memory (xs : List Item) : Heap Unit :=
  ⟨dense xs 2 :: dense xs (2+xs.length) :: (xs.map row ++ xs.map row),()⟩

def fields (h : Heap Unit) (j : Nat) (p : Item) :=
  inspect h j (field "type") (textValue p.kind) ∧
  inspect h j (field "value") (textValue p.value) ∧
  inspect h j (field "source") (textValue p.origin.name)

theorem reads {h : Heap Unit} {j p} (node : h.node j = some (row p)) : fields h j p :=
  ⟨fun _ => ⟨_,.own node rfl,.data⟩,fun _ => ⟨_,.own node rfl,.data⟩,
   fun _ => ⟨_,.own node rfl,.data⟩⟩

variable {xs : List Item} {i p}

theorem located (hit : item xs i = some p) (tail : List Object) :
    (Heap.mk (xs.map row ++ tail) ()).node i = some (row p) := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => cases hit;rfl
    | succ k => exact ih hit

theorem records (hit : item xs i = some p) :
    (memory xs).node (2+i) = some (row p) ∧
    (memory xs).node (2+xs.length+i) = some (row p) := by
  rw [Nat.add_assoc,Nat.succ_add 1 i,Nat.succ_add 0 i,Nat.zero_add,
    Nat.succ_add 1 (xs.length+i),Nat.succ_add 0 (xs.length+i),Nat.zero_add]
  have second := located hit []
  rw [List.append_nil] at second
  have shift := DateFraction.skip (xs.map row) (xs.map row) i
  rw [List.length_map] at shift
  exact ⟨located hit _,shift.trans second⟩

structure Compared (xs : List Item) (i : Nat) (p : Item) : Prop where
  left : inspect (memory xs) 0 (Assign.indexKey i) (.object (2+i))
  right : inspect (memory xs) 1 (Assign.indexKey i) (.object (2+xs.length+i))
  distinct : 2+i ≠ 2+xs.length+i
  fromResult : fields (memory xs) (2+i) p
  fromLiteral : fields (memory xs) (2+xs.length+i) p

theorem compared (bound : xs.length ≤ Arrays.maxLength)
    (hit : item xs i = some p) (inside : i < xs.length) : Compared xs i p := by
  have a := NumberSpan.lookup hit 2
  have b := NumberSpan.lookup hit (2+xs.length)
  have fits (k) : (refs k xs).length ≤ Arrays.maxLength := by rw [NumberSpan.count];exact bound
  have start : (memory xs).node 0 = some (dense xs 2) := rfl
  have endNode : (memory xs).node 1 = some (dense xs (2+xs.length)) := rfl
  have size : 2+i < 2+xs.length+i :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside 2) (Nat.le_add_right _ _)
  exact ⟨fun _ => ⟨_,.own start (ArrayJoin.Dense.property id (fits _) a),.data⟩,
    fun _ => ⟨_,.own endNode (ArrayJoin.Dense.property id (fits _) b),.data⟩,
    Nat.ne_of_lt size,reads (records hit).1,reads (records hit).2⟩

end JsProof.Objects.Intl.Subsecond.Range
