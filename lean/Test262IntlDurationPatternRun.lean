import Test262IntlDurationPatternInput

/-!
Combine source inputs, the resolved public fields, and a checked agreement of the two plans. The text claim is quantified over every consistent number-part and list-template environment satisfying the explicit locale, separator and exponent gates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPattern
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationStyles (Success object)

def compatible (p : Program) (two : Bool) :=
  match Styles.resolve (object (cfg p)) two with
  | some ⟨_,.ok s⟩ => Render.check s (direct p.fields)
  | _ => false

def verify (p : Program) :=
  valid p.fields && compatible p false && compatible p true

structure Related (p : Program) (two : Bool) (s : Styles.Slots) : Prop where
  prelude : Success .en (cfg p) two s
  helper : ∀ locale numbers k, k ∈ Helper.names →
    Intl.ResultField.Visible (IntlDurationStyles.returned (cfg p) s locale numbers)
      (IntlDurationStyles.atOptions (cfg p)).nodes.length k (s.project k)
  result : Agreement s (direct p.fields)

theorem related {p : Program} {two} (ok : compatible p two = true) :
    ∃ s, Related p two s := by
  rw [compatible] at ok
  cases eq : Styles.resolve (object (cfg p)) two with
  | none => rw [eq] at ok;cases ok
  | some a =>
    obtain ⟨ks,r⟩ := a
    rw [eq] at ok
    cases r with
    | error => cases ok
    | ok s =>
      have init := IntlDurationStyles.success .en eq (s:=s) rfl
      refine ⟨s,init,fun l n => ?_,Render.agreed ok⟩
      exact Helper.readOnly s (Heap.allocate_preserves (IntlDurationStyles.stable _).root _)
        (init.output l n).node

structure Runs (parts : Bool) (p : Program) : Prop where
  called : Invoked parts p.fields
  result : ∀ two, ∃ s, Related p two s

theorem runs {p : Program} (parts : Bool) (ok : verify p = true) :
    Runs parts p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨invoked ok.1.1 parts,?_⟩
  intro two
  cases two
  · exact related ok.1.2
  · exact related ok.2

abbrev Passed := Runs false

theorem verified {p : Program} (ok : verify p = true) : Passed p := runs false ok

end JsProof.Test262.IntlDurationPattern
