import Test262IteratorResizeSliceSyntax

/-!
The assignment loop stores i + 1 using the actual element codec. The
buffer image preserves every disjoint cell including the zero suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorResize (span)
open ForOf.Resize (scalar conversion)
open TypedArrays (SetRead)

def seed (size : Nat) : Nat → Buffer
  | 0 => IteratorStable.empty size
  | n+1 => IteratorStable.setCell (seed size n) n (n+1)

theorem seed_size (size n : Nat) : (seed size n).size = size := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

inductive Stored (e : Element) (le : Bool) (size : Nat) : Nat → Block → Prop where
  | empty : Stored e le size 0 (extent e size zeros)
  | more : Stored e le size n b →
      SetRead (span e size) (format e) le n (conversion e (n+1))
        (.primitive (scalar e (n+1))) b.data contents →
      Stored e le size (n+1) (extent e size contents)

theorem seeded {n size : Nat} (fit : n ≤ size) (small : size ≤ 8) (e : Element) (le : Bool) :
    ∃ b, Stored e le size n b ∧ Image e le (seed size n) b := by
  induction n with
  | zero => exact ⟨_,.empty,IteratorStable.empty_image e le small⟩
  | succ n ih =>
    obtain ⟨b,done,original⟩ := ih (Nat.le_of_succ_le fit)
    have lt : n < (seed size n).size := by rw [seed_size];exact fit
    obtain ⟨bytes,set,after⟩ := IteratorStable.writeCell (v:=n+1) original lt
      (Nat.lt_of_le_of_lt (Nat.le_trans fit small) (by decide))
    rw [seed_size] at set after
    exact ⟨_,.more done set,after⟩

def Case.init (c : Case) := seed c.size c.writes
def Case.region (c : Case) := IteratorSearch.view c.fixed c.size

theorem ready (c : Case) (e : Element) :
    (c.region.view e).offset % e.bytes = 0 ∧ (c.region.view e).Fits (c.size*e.bytes) := by
  apply IteratorResize.construct
  rw [Case.region,IteratorSearch.view]
  cases c.fixed <;> simp only [Region.endPos,Bool.false_eq_true,ite_false,
    ite_true,Option.getD_none,Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le]
end JsProof.Test262.IteratorResizeSlice
