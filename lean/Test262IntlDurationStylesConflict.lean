import Test262IntlDurationStylesProgram
import Test262IntlDurationStylesMutable
import Test262Reflexivity

/-!
Every constructor attempt on the shared bag is reached after the indicated successful assignment. Abrupt style validation exits before the next unit or fractionalDigits. No instance escapes these failed constructions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Axis Store)
open Intl.Duration.Styles
open IntlBrand (r)
open IntlUnboundMethods (ops)

theorem checked {o : Object} {a : Attempt} {two}
    (ok : check o a two = true) :
    resolve o two = some ⟨through a.axis,.error (expected a two)⟩ := by
  cases h : resolve o two with
  | none => rw [check,h] at ok;cases ok
  | some v =>
    obtain ⟨names,out⟩ := v
    rw [check,h] at ok
    cases out with
    | ok => cases ok
    | error e =>
      have hit : names = through a.axis ∧ e = expected a two := of_decide_eq_true ok
      rw [hit.1,hit.2]

structure Rejected (h : Store) (o : Object) (a : Attempt) : Prop where
  created : Intl.instanceAt ops (fun _ => r.holder) r.ctor h =
    some (.normal h.nodes.length,trial h)
  chosen : Intl.Canonical.Selected [] Request.empty.tags []
  conflict : ∀ two, Observed (trial h) index o two ⟨through a.axis,.error (expected a two)⟩
  after : Ready (trial h) o

inductive Executed : Store → Object → List Command → Store → Prop where
  | done : Ready h o → Executed h o [] h
  | change : (∀ call, Objects.set call h index (Intl.Options.field k.name)
      (text v.name) (.object index) 2 = some (.normal true,write h o k v)) →
      Executed (write h o k v) (edit o k v) rest out →
      Executed h o (.put k v::rest) out
  | attempt : Rejected h o a →
      Executed (trial h) o rest out →
      Executed h o (.assertThrows a::rest) out

theorem executed {cs : List Command} {o : Object} {h : Store}
    (before : Ready h o) (ok : run o cs = true) : ∃ out, Executed h o cs out := by
  induction cs generalizing o h with
  | nil => exact ⟨h,.done before⟩
  | cons c cs ih =>
    cases c with
    | put k v =>
      obtain ⟨t,tail⟩ := ih (before.edited k v) ok
      exact ⟨t,.change (before.editSet k v) tail⟩
    | assertThrows a =>
      rw [run,Bool.and_eq_true,Bool.and_eq_true] at ok
      obtain ⟨t,tail⟩ := ih before.kept ok.2
      refine ⟨t,.attempt ⟨before.allocated,.done,?_,before.kept⟩ tail⟩
      intro two
      apply observed before.kept.node before.kept.root before.plain
      cases two
      · exact checked ok.1.1
      · exact checked ok.1.2

theorem allConflicts : ∃ out, Executed start (Intl.Digits.Access.literal []) commands out :=
  executed initial (by kernel_rfl)

end JsProof.Test262.IntlDurationStyles
