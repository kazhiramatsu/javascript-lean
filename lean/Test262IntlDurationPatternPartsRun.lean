import Test262IntlDurationPatternPartsRead
import Test262IntlDurationPatternRun
import ObjectIntlDurationRowLoop

/-!
Apply the independent Spec and Helper plan equality to two separate arrays. Both options for TwoDigitHours and every conforming lower-level data source in the stated size envelope are included.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPatternParts
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationPattern (direct Related Invoked)

def verify (p : Program) := IntlDurationPattern.verify p.base

def Compared (zip : Bool) (s : Styles.Slots) (d : Record) :=
  ∃ t, Helper.read s = some t ∧ ∀ ld, Host ld s t d →
    Capacity.Sized ld.en (Spec.build ld.separators s d) →
    ∃ p, Agrees ld s t d p ∧ ∀ (heap : Heap Unit), heap.node 0 = some {} →
      Rows.Compared zip heap (Spec.parts (ld.data ld.chosen) p) (Helper.parts ld.en p)

theorem compare (zip : Bool) {s d} (done : Agreement s d) : Compared zip s d := by
  obtain ⟨t,opts,run⟩ := done
  refine ⟨t,opts,?_⟩
  intro ld host size
  obtain ⟨p,e⟩ := run ld host
  rw [e.spec] at size
  refine ⟨p,e,fun _ root => Rows.compared zip e.parts root ?_⟩
  rw [e.locale,ld.consistent]
  exact Capacity.limit e.spec size

structure Passed (p : Program) : Prop where
  method : Invoked true p.base.fields
  result : ∀ two, ∃ s, Related p.base two s ∧
    Compared p.zip s (direct p.base.fields)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have h := IntlDurationPattern.runs true (p:=p.base) ok
  refine ⟨h.called,?_⟩
  intro two
  obtain ⟨s,r⟩ := h.result two
  exact ⟨s,r,compare p.zip r.result⟩
end JsProof.Test262.IntlDurationPatternParts
