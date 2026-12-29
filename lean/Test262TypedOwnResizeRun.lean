import Test262TypedOwnResizeObserve
import Test262TypedGetterObserve
import ObjectResizableView

/-!
ArrayBuffer.prototype.resize may throw for lack of resources.
Verify both the successful update and the catch branch with the unchanged
block, including the remainder of the sequence after *every* outcome.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

open TypedGetter (Exact Width exact_width width)
open Resizable (Initialized Resize resized)

def first (e : Element) : Block := ⟨4*e.bytes,5*e.bytes,DataViews.zeros⟩

def Change.caught (c : Change) (old : Text) := c.failure.getD old

def solve (has fixed : Bool) : Nat → Text → List Change → Bool
  | _,_,[] => true
  | n,old,c::rest =>
    decide (c.target ≤ 5) &&
    (check has fixed c.target c.success && solve has fixed c.target c.success rest) &&
    (check has fixed n (c.caught old) && solve has fixed n (c.caught old) rest)

inductive Runs (has fixed : Bool) (e : Element) : Block → Text → List Change → Prop where
  | nil : Runs has fixed e b old []
  | step {c : Change} :
      Exact (e.bytes*c.target) →
      Resize 0 b (e.bytes*c.target) true (true,next) →
      Observed has ((region fixed).record e next) c.success →
      Runs has fixed e next c.success more →
      Resize 0 b (e.bytes*c.target) false (false,b) →
      Observed has ((region fixed).record e b) (c.caught old) →
      Runs has fixed e b (c.caught old) more →
      Runs has fixed e b old (c :: more)

theorem runs {has fixed : Bool} {n : Nat} {b : Block} {e : Element}
    {cs : List Change} {old : Text}
    (small : n ≤ 5) (size : b.size = n*e.bytes) (max : b.maximum = 5*e.bytes)
    (ok : solve has fixed n old cs = true) : Runs has fixed e b old cs := by
  induction cs generalizing n b old with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨success,failure⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨limit,yes⟩ := Bool.and_eq_true_iff.mp success
    obtain ⟨yesHere,yesNext⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨noHere,noNext⟩ := Bool.and_eq_true_iff.mp failure
    have bound := of_decide_eq_true limit
    have space : e.bytes*c.target ≤ b.maximum := by
      rw [max,Nat.mul_comm e.bytes]
      exact Nat.mul_le_mul_right _ bound
    have eq : (resized 0 b (e.bytes*c.target)).size = c.target*e.bytes :=
      Nat.mul_comm e.bytes _
    exact .step ((Nat.mul_comm _ _).symm ▸ exact_width (Nat.le_trans bound (by decide)) e)
      (.transferred space) (checked bound eq yesHere) (ih bound eq max yesNext)
      (.unavailable space) (checked small size noHere) (ih small size max noNext)

structure Started (p : Program) (e : Element) : Prop where
  unit : Width e
  offset : Exact e.bytes
  length : p.fixed = true → Exact 2
  initial : Exact (e.bytes*4)
  maximum : Exact (e.bytes*5)
  created : Initialized IteratorResize.owner ((region p.fixed).view e) (first e)
    ((region p.fixed).record e (first e))
  observed : Observed p.has ((region p.fixed).record e (first e)) p.initial
  executed : Runs p.has p.fixed e (first e) p.initial p.changes

def verify (p : Program) :=
  check p.has p.fixed 4 p.initial && solve p.has p.fixed 4 p.initial p.changes

theorem started {p : Program} (ok : verify p = true) (e : Element) : Started p e := by
  obtain ⟨initial,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨width _,?_,fun _ => DataViews.index_natural (by decide),?_,?_,⟨?_,?_,rfl⟩,
    checked (n:=4) (by decide) rfl initial,runs (n:=4) (by decide) rfl rfl rest⟩
  · have h := exact_width (n:=1) (by unfold TypedGetter.Small;decide) e
    rw [Nat.one_mul] at h
    exact h
  · rw [Nat.mul_comm]
    exact exact_width (by unfold TypedGetter.Small;decide) _
  · rw [Nat.mul_comm]
    exact exact_width (by unfold TypedGetter.Small;decide) _
  · change (1*e.bytes) % e.bytes = 0
    rw [Nat.one_mul,Nat.mod_self]
  · apply (IteratorResize.fits _ _ 4).mpr
    cases p.fixed <;> decide
end JsProof.Test262.TypedOwnResize
