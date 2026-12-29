import Test262TypedRABRestoredStore

/-!
A cut to k elements, growth to n and growth to the allocation limit
use the same resizable block. A previous write is recovered exactly
when the whole element fit below the first cut. No subsequent read
can recover discarded bytes, even after an in-range index was written
while the whole fixed-length view was out of bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Visits)
open TypedArrayIndex (Snapshot)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrayResize (format)
open IteratorResize (span)
open ForOf.Resize (load scalar conversion)
open Assign (indexKey)

variable {e : Element} {le : Bool} {n m k i : Nat} {b s t u : Block}

def value (k i : Nat) := if i < k then i else 0

def fresh (e : Element) (n m : Nat) : Block := ⟨n*e.bytes,m*e.bytes,zeros⟩

theorem allocated (e : Element) (le : Bool) (n m i : Nat) :
    load e le i (fresh e n m) = .primitive (scalar e 0) := by
  change (format e).decode (DataViews.pack (zeros 0) le (i*e.bytes) e.bytes) = _
  rw [DataViews.pack_zero (bytes:=zeros) (fun _ => rfl),ForOf.Resize.zero]

structure Sequence (e : Element) (n m k : Nat) (b s t u : Block) : Prop where
  cut : Resize 0 b (k*e.bytes) true (true,s)
  grow : Resize 0 s (n*e.bytes) true (true,t)
  expand : Resize 0 t (m*e.bytes) true (true,u)

theorem sequence (e : Element) (small : k < n) (room : n ≤ m) (max : b.maximum = m*e.bytes) :
    ∃ s t u, Sequence e n m k b s t u := by
  have limit : n*e.bytes ≤ b.maximum := by rw [max];exact Nat.mul_le_mul_right _ room
  have cut := Resize.transferred (id:=0)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small)) limit)
  have grow := Resize.transferred (id:=0) (b:=resized 0 b (k*e.bytes)) limit
  have expand := Resize.transferred (id:=0) (b:=resized 0 (resized 0 b (k*e.bytes)) (n*e.bytes))
    (Nat.le_of_eq max.symm)
  exact ⟨_,_,_,cut,grow,expand⟩

theorem Sequence.outside (a : Sequence e n m k b s t u) (cut : k < n) :
    s.size < n*e.bytes := by
  rw [a.cut.copied.2.2.1]
  exact Nat.mul_lt_mul_of_pos_right cut e.positive

theorem Sequence.restore (a : Sequence e n m k b s t u) (size : b.size = n*e.bytes)
    (old : load e le i b = .primitive (scalar e i)) (valid : i < n) :
    load e le i t = .primitive (scalar e (value k i)) := by
  have bound := Nat.mul_le_mul_right e.bytes (show i+1 ≤ n from valid)
  rw [value]
  by_cases ok : i < k
  · have fit := Nat.mul_le_mul_right e.bytes (show i+1 ≤ k from ok)
    rw [ite_eq_left ok,ForOf.Resize.sameBytes (by rw [a.cut.copied.2.2.1];exact fit) bound a.grow,
      ForOf.Resize.sameBytes (by rw [size];exact bound) fit a.cut,old]
  · rw [ite_eq_right ok]
    have first : s.size ≤ i*e.bytes := by
      rw [a.cut.copied.2.2.1]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_lt ok)
    exact ForOf.Resize.grownBytes first bound a.grow

theorem Sequence.keep (a : Sequence e n m k b s t u) (room : n ≤ m) (valid : i < n) :
    load e le i u = load e le i t := by
  have bound := Nat.mul_le_mul_right e.bytes (show i+1 ≤ n from valid)
  exact ForOf.Resize.sameBytes (by rw [a.grow.copied.2.2.1];exact bound)
    (Nat.le_trans bound (Nat.mul_le_mul_right _ room)) a.expand

def SeenAll (e : Element) (le : Bool) (n : Nat) (f : Nat → Nat) (b : Block) : Prop :=
  ∀ i, i < n → Observed (snap e le n b) i true (.primitive (scalar e (f i)))

theorem seen (size : n*e.bytes ≤ b.size) (small : n ≤ 10) {f : Nat → Nat}
    (each : ∀ i, i < n → load e le i b = .primitive (scalar e (f i))) : SeenAll e le n f b := by
  intro i valid
  rw [← each i valid]
  exact read size (Nat.lt_of_lt_of_le valid small) valid

theorem restored (a : Sequence e n m k b s t u) (small : n ≤ 10) (room : n ≤ m)
    (size : b.size = n*e.bytes)
    (old : ∀ i, i < n → load e le i b = .primitive (scalar e i)) :
    SeenAll e le n (value k) t ∧ SeenAll e le n (value k) u := by
  have all : ∀ i, i < n → load e le i t = .primitive (scalar e (value k i)) :=
    fun i ok => a.restore size (old i ok) ok
  refine ⟨seen (Nat.le_of_eq a.grow.copied.2.2.1.symm) small all,
    seen (by rw [a.expand.copied.2.2.1];exact Nat.mul_le_mul_right _ room) small ?_⟩
  exact fun i valid => (a.keep room valid).trans (all i valid)
end JsProof.Test262.TypedRABRestored
