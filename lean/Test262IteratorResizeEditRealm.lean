import Test262IteratorResizeEditBytes
import ObjectArrayRange

/-!
An integer-indexed exotic receiver over a typed view of one backing
buffer. Ordinary Array methods are borrowed. Only supported element
stores succeed. Erasing or allocating elements is outside this profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


abbrev Memory := Heap Buffer

def memory (s : Buffer) : Memory := ⟨IteratorResize.heap.nodes,s⟩

def fetch (r : Region) (big : Bool) (h : Memory) (id : Nat) (k : Key) : Option V := do
  guard (id = owner)
  if k = lengthKey then return num (cells r h.extra)
  return (atIndex big r h.extra (← k.arrayIndex)).getD .undef

def existsAt (r : Region) (big : Bool) (h : Memory) (id : Nat) (k : Key) : Option Bool := do
  guard (id = owner)
  return (atIndex big r h.extra (← k.arrayIndex)).isSome

def pureResult {α : Type} (h : Memory) (v : Option α) :=
  v.map fun x => (Completion.normal x,h)

def convert (h : Memory) : V → Option (Outcome Buffer ArraySearch.Offset)
  | .primitive .undef => some (.normal (.natural 0),h)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def fromValue : V → Option Nat
  | .primitive (.number x) => Arrays.asLength x
  | .primitive (.big i) => some i.toNat
  | _ => none

def put (r : Region) (big : Bool) (h : Memory) (id : Nat) (key : Key) (v : V) :
    Option (Outcome Buffer Unit) := do
  guard (id = owner)
  let n ← fromValue v
  guard (decide (n < 21 ∧ v = emitted big n))
  let k ← key.arrayIndex
  guard (decide (k < cells r h.extra))
  return (.normal (),{h with extra := setCell h.extra (r.offset+k) n})

def base (r : Region) (big : Bool) : ArraySearch.Ops Buffer where
  box _ _ := none
  get h i k := pureResult h (fetch r big h i k)
  has h i k := pureResult h (existsAt r big h i k)
  convert := convert

def ops (r : Region) (big : Bool) : ArrayRange.Ops Buffer where
  edit := {
    base:=base r big
    allocate:=fun _ _ _ => none
    create:=fun _ _ _ _ => none
    put:=put r big
    erase:=fun _ _ _ => none }
  fresh _ _ := none
  rangeError h := (.undef,h)

variable {r : Region} {e : Element} {le : Bool} {h : Memory} {b : Block} {k : Nat}

theorem length (r : Region) (image : Image e le h.extra b) :
    (base r (format e).big).get h owner lengthKey =
      some (.normal (num ((r.record e b).length.getD 0)),h) := by
  rw [IteratorResizeCallback.length_read image]
  rfl

theorem has (image : Image e le h.extra b) (small : k < Arrays.maxLength) :
    (base r (format e).big).has h owner (indexKey k) =
      some (.normal (concrete r e le b k).isSome,h) := by
  change pureResult h (existsAt _ _ _ _ _) = _
  rw [existsAt,Arrays.indexKey_parses small,IteratorResizeCallback.projected image]
  rfl

theorem read (image : Image e le h.extra b) (small : k < Arrays.maxLength) :
    (base r (format e).big).get h owner (indexKey k) =
      some (.normal ((concrete r e le b k).getD .undef),h) := by
  change pureResult h (fetch _ _ _ _ _) = _
  rw [fetch,Arrays.indexKey_parses small,IteratorResizeCallback.projected image]
  dsimp only [guard,ite_eq_left (Eq.refl owner),Option.bind,pure,Pure.pure]
  rw [ite_eq_right (Arrays.indexKey_not_length small)]
  rfl
end JsProof.Test262.IteratorResizeEdit
