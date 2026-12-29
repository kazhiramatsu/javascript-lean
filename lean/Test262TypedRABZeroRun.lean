import Test262TypedRABZeroStorage
import Test262TypedRABBoundNumber

/-!
Follow the same receiver and resizable block across all start indices.
Fresh result and reference objects use local projections in each step.
They are not read by later calls, and neither aliases the source block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedSpecies (Memory resultId outputBuffer selection)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayFamily (Family)
open TypedArrays.Species (big)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrays.Window (Span Transfer Invoked)
open TypedArrayResize (format)
open TypedSpecies (sourceBuffer)
open TypedArrays.Window (Prepared)
open TypedRABSpan (Converted)
open IteratorSearch (start update)
open TypedRABBound (Exact)

abbrev Ready (it : Iteration) := it.fill ≤ 10 ∧ it.shrink = 0

structure Step (e k : Element) (c : Choice) (le : Bool)
    (n i x : Nat) (b t : Block) : Prop where
  inside : i ≤ n
  number : Exact i
  difference : Exact (n-i) ∧ n-i+i = n
  increment : Exact (i+1)
  writes : Written e n x le b t
  method : TypedSpecies.Inherited ⟨e,0,none⟩ .slice
  validated : TypedRABCallback.validated (source e n) = .normal (source e n)
  valueOf : Converted (change i)
  startAt : Prepared (TypedRABSpan.ops (change i)) (source e n)
    (TypedRABSpan.request .slice n (.first .omitted)) start
    (.normal (span n i),update start)
  empty : (source e 0).capacity = .live t.size
  selected : c.Applied
  invoked : Invoked (ops c e k (n-i)) (source e n) (span n i) c.home
    (.normal (moved e k n i),c.after)
  copied : NoTransfer e k n i le t.data
  compared : Equal k (n-i) le t.data

variable {e k : Element} {b t : Block} {n i x : Nat}

theorem executed (src : Numeric e) (dst : Numeric k) (c : Choice) (le : Bool)
    (inside : i ≤ n) (small : n ≤ 10) (tiny : x ≤ 10) (fits : b.maximum = n*e.bytes) :
    ∃ t, Step e k c le n i x b t := by
  have bound := Nat.le_trans small (show 10 ≤ ArraySearch.limit by decide)
  have last := Nat.le_trans (Nat.succ_le_succ (Nat.le_trans inside small))
    (show 11 ≤ ArraySearch.limit by decide)
  have short := Nat.le_trans (Nat.sub_le n i) small
  obtain ⟨t,effects⟩ := written src tiny small le fits
  refine ⟨t,inside,TypedRABBound.exact (Nat.le_trans inside bound),
    ⟨TypedRABBound.exact (Nat.le_trans (Nat.sub_le n i) bound),Nat.sub_add_cancel inside⟩,
    TypedRABBound.exact last,effects,TypedSpecies.lookup _ _,
    TypedSpeciesDefault.valid_result (length e n),IteratorSearch.valueOf _,
    prepared _ inside bound,?_,c.applied,invoked (dst.1.trans src.1.symm) _ _ _,
    idle _ _ _ _ _ _,equal short _ _ _⟩
  change TypedArrays.Capacity.live (0*e.bytes) = _
  rw [Nat.zero_mul,effects.size]

inductive Trace (e k : Element) (c : Choice) (le : Bool)
    (n x : Nat) : Nat → Block → Block → Prop
  | done {i : Nat} {b : Block} : n < i → Trace e k c le n x i b b
  | advance {i : Nat} {b m t : Block} : Step e k c le n i x b m → Trace e k c le n x (i+1) m t →
      Trace e k c le n x i b t

theorem trace (src : Numeric e) (dst : Numeric k) (c : Choice) (le : Bool)
    (small : n ≤ 10) (tiny : x ≤ 10) (fits : b.maximum = n*e.bytes)
    {d : Nat} (remaining : i+d = n) :
    ∃ t, Trace e k c le n x i b t ∧ t.size = 0 ∧ t.maximum = n*e.bytes := by
  induction d generalizing i b with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    obtain ⟨t,step⟩ := executed src dst c le (Nat.le_refl n) small tiny fits
    exact ⟨t,.advance step (.done (Nat.lt_succ_self _)),step.writes.size,step.writes.capacity⟩
  | succ d ih =>
    have bound : i ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq remaining)
    obtain ⟨m,step⟩ := executed src dst c le bound small tiny fits
    have next : i+1+d = n := by rw [Nat.add_assoc,Nat.add_comm 1];exact remaining
    obtain ⟨t,rest,info⟩ := ih step.writes.capacity next
    exact ⟨t,.advance step rest,info⟩
end JsProof.Test262.TypedRABZero
