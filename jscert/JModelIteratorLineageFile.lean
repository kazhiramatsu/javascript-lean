import JModelIteratorLineageArray

/-!
Compare the two dynamically returned objects by identity. A successful run necessarily read both parent links and retained the source iterator and its original prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorParents
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open IteratorOrigin (owner Completed parent parent_iff)
open ArrayIterator (Context)
open IteratorLineage (Verified left right)

def compare (p : IteratorLineage.Program) (i : ObjectId) : Code World Unit :=
  (both p i).bind fun pair => insist (decide (pair.1 = pair.2)) (.done ())

theorem compare_iff {p : IteratorLineage.Program} {u : World} (ok : Started p.first) :
    Ends (compare p p.first.kind.owner) p.first.heap () u ↔
      Verified p ∧ u = (Context.following p.first).heap := by
  rw [compare,AsyncMachine.bind]
  constructor
  · rintro ⟨pair,t,read,done⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique read (both_run ok)
    obtain ⟨same,end'⟩ := AsyncMachine.checked.mp done
    have checked : IteratorLineage.check p = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨IteratorOrigin.started_iff.mp ok,same⟩
    exact ⟨IteratorLineage.verified checked,(AsyncMachine.unique end'
      (relation.mpr Flow.Runs.done)).2⟩
  · rintro ⟨passed,rfl⟩
    exact ⟨_,_,both_run ok,AsyncMachine.checked.mpr
      ⟨decide_eq_true passed.same,relation.mpr Flow.Runs.done⟩⟩

def Complete (p : IteratorLineage.Program) : Prop :=
  Completed p.first (owner p.first (compare p))

theorem complete_iff {p : IteratorLineage.Program} : Complete p ↔ Verified p := by
  rw [Complete,IteratorOrigin.owned_iff]
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ((compare_iff ok).mp ran).1
  · intro h
    exact ⟨h.input,_,(compare_iff h.input).mpr ⟨h,rfl⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorLineage.Pass strict src ↔
    ∃ a b, Accepted sys w (StringRegExpScan.lexCut a b) IteratorLineage.parse strict src Complete := by
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.IteratorParents
