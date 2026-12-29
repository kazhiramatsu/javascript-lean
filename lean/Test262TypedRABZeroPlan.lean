import Test262TypedRABZeroChoice
import Test262TypedRABSpanEffect
import Test262TypedSliceCastWindow

/-!
Distinguish the length before conversion, the size supplied to the
species constructor, and the recomputed amount to transfer. An empty
requested slice skips the refresh entirely. A positive request whose
source just became empty still checks the current witness.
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
open TypedArrays.Window (Prepared Refreshed reload)
open TypedArrays.Species (Produced)
open TypedSpecies (sourceBuffer)
open TypedRABSpan (Converted)
open TypedSetCopy (slots load)

def source (e : Element) (n : Nat) : Witness :=
  ⟨0,⟨e,sourceBuffer,0,none⟩,.live (n*e.bytes)⟩

def change (i : Nat) : IteratorSearch.Edit := ⟨0,.ofNat i⟩
def span (n i : Nat) : Span := ⟨i,n,false⟩

theorem length (e : Element) (n : Nat) : (source e n).length = some n := by
  have live : (source e n).view.Fits (n*e.bytes) := ⟨Nat.zero_le _,Nat.le_refl _⟩
  change (Witness.mk 0 (source e n).view (.live (n*e.bytes))).length = _
  rw [TypedArrays.live_length live]
  change some ((n*e.bytes)/e.bytes) = some n
  rw [Nat.mul_div_cancel _ e.positive]

theorem prepared {i n : Nat} (e : Element) (inside : i ≤ n) (small : n ≤ ArraySearch.limit) :
    Prepared (TypedRABSpan.ops (change i)) (source e n)
      (TypedRABSpan.request .slice n (.first .omitted)) IteratorSearch.start
      (.normal (span n i),IteratorSearch.update IteratorSearch.start) := by
  have before : TypedArrays.Window.snapshot (source e n) .slice = some n := length e n
  have step := TypedRABSpan.prepared before (change i) (.first .omitted)
  have first : ArrayEdit.relative n (ArraySearch.truncate (.ofNat i)) = i := by
    rw [ArraySearch.trunc_nat (Nat.le_trans (Nat.le_trans inside small) (by decide))]
    exact Nat.min_eq_right inside
  have cut : TypedRABSpan.cut .slice (source e n).view.fixed n (change i) (.first .omitted)
      = span n i := congrArg (fun j => Span.mk j n false) first
  rw [cut] at step
  exact step

def ops (c : Choice) (e k : Element) (count : Nat) :
    TypedArrays.Species.Ops TypedSpecies.State :=
  let dst := fresh k count
  { TypedSpeciesDefault.returned c.ctor (.size count) dst c.allocate with
    slots:=fun _ => slots (source e 0) dst
    load:=fun _ => load (source e 0) dst }

theorem produced {e k : Element} (same : big k = big e) (c : Choice) (n count : Nat) :
    Produced (ops c e k count) (source e n) (.size count) c.home
      (.normal (fresh k count),c.after) := by
  have pair := TypedSetCopy.pair (a:=source e 0) (b:=fresh k count)
    (show 0 ≠ resultId by decide)
    (fun bad => False.elim ((show sourceBuffer ≠ outputBuffer by decide) bad))
    (length e 0) (fresh_length _ _)
  refine .normal (a:=c.ctor) (t:=c.selected) c.applied.getter
    (.normal (a:=.object resultId) (t:=c.after) ?_ ?_)
  · change (if c.ctor = c.ctor ∧ TypedArrays.Species.Arguments.size count = .size count
      then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩];rfl
  · exact Prod.ext (TypedArrays.Species.validated.mpr
      ⟨TypedSliceCast.validated pair.target,⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,same⟩⟩) rfl

def moved (e k : Element) (n i : Nat) : Transfer :=
  let result := fresh k (n-i)
  if n-i = 0 then .empty result else .copy result (source e 0) i 0

theorem invoked {e k : Element} (same : big k = big e) (c : Choice) (n i : Nat) :
    Invoked (ops c e k (n-i)) (source e n) (span n i) c.home
      (.normal (moved e k n i),c.after) := by
  refine .normal (produced same c n (n-i)) ⟨?_,rfl⟩
  unfold moved
  split
  · exact .skip (by assumption)
  · next positive =>
      have current : reload ((ops c e k (n-i)).load c.after) (source e n) = source e 0 :=
        rfl
      have found := Refreshed.bytes (read:=(ops c e k (n-i)).load c.after)
        (src:=source e n) (result:=fresh k (n-i)) (span:=span n i)
        (Nat.pos_of_ne_zero positive) (current ▸ length e 0 : (reload
          ((ops c e k (n-i)).load c.after) (source e n)).length = some 0)
      rw [current,Nat.min_zero,Nat.zero_sub] at found
      exact found
end JsProof.Test262.TypedRABZero
