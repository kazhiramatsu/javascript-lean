import ObjectTypedRangeEdition
import Test262TypedRABCopySyntax

/-!
The source and destination share the same tracking view. Refine
the clipped lane permutation into a byte loop. This includes
descending writes for overlapping ranges and the untouched suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open TypedArrays.Ranges (live original copy25 copy26)
open TypedArrays.Ranges (Changed placed26 read_original live_bounds)
open ForOf.Resize (load observed number_of_scalar)

def tracking : Region := ⟨0,none⟩
def moved (s : Buffer) (c : Copy) : Buffer :=
  ⟨s.size,fun i => s.cell (original c (live c s.size) i)⟩

def written (e : Element) (b : Block) (c : Copy) (n : Nat) :=
  {b with data:=copy26 (tracking.view e) c n b.data}

def values (s : Buffer) :=
  (List.range s.size).map fun i => Datum.number (.ofNat (s.cell i))

variable {s : Buffer} {b t : Block} {e : Element} {le : Bool} {c : Copy} {i n : Nat}

theorem inBounds (c : Copy) (inside : i < n) :
    original c (live c n) i < n := by
  unfold original
  split
  · next hit =>
    have within : i-c.target < live c n := by
      exact Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le hit.1];exact hit.2)
    exact (live_bounds within).1
  · exact inside

theorem read_word (e : Element) (le : Bool) (b : Block) (i : Nat) :
    load e le i b = (format e).decode
      ((TypedArrays.Transfer.lane (tracking.view e) le i).read b.data) := by
  change (format e).decode (DataViews.pack (b.data 0) le (i*e.bytes) e.bytes) =
    (format e).decode (DataViews.pack (b.data 0) le (0*e.bytes + i*e.bytes) e.bytes)
  rw [Nat.zero_mul,Nat.zero_add]

theorem copied (image : Image e le s b) (c : Copy) :
    Image e le (moved s c) (written e b c s.size) := by
  refine ⟨image.bound,image.size,image.max,?_⟩
  intro j inside
  refine Eq.trans ?_ (image.atIndex _ (inBounds c inside))
  rw [read_word,read_word e le b]
  exact congrArg (format e).decode (read_original (placed26 _ _ _ _) _ _)

structure Observation (s : Buffer) (e : Element) (le : Bool) (b : Block) (ys : List Datum) : Prop where
  image : Image e le s b
  length : (tracking.record e b).length = some s.size
  data : ∀ i, i < s.size → observed (load e le i b) = some (.ofNat (s.cell i))
  same : values s = ys

theorem observed_all (image : Image e le s b) :
    Observation s e le b (values s) := by
  refine ⟨image,?_,?_,rfl⟩
  · rw [IteratorResize.measured image]
    simp only [tracking,Region.length,Region.endPos,Option.getD_none,
      Nat.zero_add,Nat.zero_le,ite_true,Nat.sub_zero]
  · intro j hit
    rw [image.atIndex _ hit,number_of_scalar]
end JsProof.Test262.TypedRABCopy
