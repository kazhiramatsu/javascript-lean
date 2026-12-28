import Test262IteratorResizeCallbackRead

/-!
ECMA-262 (2025) §§10.4.5, 23.2.3.21. Restrict integer keys to
canonical nonnegative array indices. The length getter returns zero
when the view is out of bounds. An invalid HasProperty is false, whereas
Get still returns the JavaScript value undefined. Both use a fresh
witness at the instant of the observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

def emitted (big : Bool) (n : Nat) : V :=
  .primitive (if big then .big (.ofNat n) else .number (.ofNat n))

def cells (r : Region) (s : Buffer) := (r.length s.size).getD 0

def atIndex (big : Bool) (r : Region) (s : Buffer) (k : Nat) : Option V :=
  if k < cells r s then some (emitted big (s.cell (r.offset+k))) else none

def live (w : Witness) (i : Nat) : Bool := decide (i < w.length.getD 0)

def concrete (r : Region) (e : Element) (le : Bool) (b : Block) (k : Nat) : Option V :=
  if live (r.record e b) k then some (load e le (r.offset+k) b) else none

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}

theorem fits (r : Region) (s : Buffer) : r.offset + cells r s ≤ max r.offset s.size := by
  unfold cells
  cases ok : r.length s.size with
  | none => exact Nat.le_max_left ..
  | some n => exact Nat.le_trans (IteratorResize.room ok) (Nat.le_max_right ..)

theorem in_range {k : Nat} (valid : k < cells r s) : r.offset+k < s.size := by
  unfold cells at valid
  cases ok : r.length s.size with
  | none => rw [ok] at valid;cases valid
  | some n =>
    rw [ok] at valid
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left valid _) (IteratorResize.room ok)

theorem length_read (image : Image e le s b) (r : Region) :
    (r.record e b).length.getD 0 = cells r s := by
  rw [IteratorResize.measured image];rfl

theorem projected (image : Image e le s b) (r : Region) (k : Nat) :
    concrete r e le b k = atIndex (format e).big r s k := by
  rw [concrete,live,length_read image,atIndex]
  by_cases hit : k < cells r s
  · rw [ite_eq_left (decide_eq_true hit),ite_eq_left hit,image.atIndex _ (in_range hit)]
    rfl
  · rw [ite_eq_right (fun eq => hit (of_decide_eq_true eq)),ite_eq_right hit]

theorem missing (image : Image e le s b) {i : Nat} (gone : ¬ i < cells r s) :
    live (r.record e b) i = false ∧ (concrete r e le b i).getD .undef = .undef := by
  rw [live,length_read image,decide_eq_false_iff_not,projected image,atIndex,ite_eq_right gone]
  exact ⟨gone,rfl⟩

theorem converted (big : Bool) (n : Nat) :
    observed (emitted big n) = some (.ofNat n) := by cases big <;> rfl

structure State where
  resized : Bool := false
  logRev : List Datum := []

abbrev Memory := Heap State

structure Plan where
  original : Buffer
  region : Region
  change : Option Change

def Plan.resized (p : Plan) : Buffer :=
  match p.change with
  | none => p.original
  | some u => p.original.after u.size

def Plan.atState (p : Plan) (s : State) : Buffer := if s.resized then p.resized else p.original
def Plan.count (p : Plan) (h : Memory) := cells p.region (p.atState h.extra)
def Plan.read (p : Plan) (big : Bool) (h : Memory) :=
  atIndex big p.region (p.atState h.extra)

def getSlot (p : Plan) (big : Bool) (h : Memory) (id : ObjectId) (key : Key) :
    Option (Outcome State V) := do
  guard (id = owner)
  if key = lengthKey then return (.normal (ArrayFrom.index (p.count h)),h)
  let i ← key.arrayIndex
  return (.normal ((p.read big h i).getD .undef),h)

def hasSlot (p : Plan) (big : Bool) (h : Memory) (id : ObjectId) (key : Key) :
    Option (Outcome State Bool) := do
  guard (id = owner)
  let i ← key.arrayIndex
  return (.normal (p.read big h i).isSome,h)

def convert (h : Memory) : V → Option (Outcome State ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def base (p : Plan) (big : Bool) : ArraySearch.Ops State where
  box _ _ := none
  get := getSlot p big
  has := hasSlot p big
  convert := convert
end JsProof.Test262.IteratorResizeCallback
