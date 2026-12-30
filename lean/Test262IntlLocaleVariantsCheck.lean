import ObjectIntlLocaleVariantsIndependent

/-!
Each assertion has an explicit expression, expected primitive and
possible presence check. A record is built once per group. The neutral
profile excludes any dependency on caseFirst and numeric overrides.
The capability profile additionally checks a concrete failing tag when
one of the optional keywords is missing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleVariants
open Values Objects


open Intl.LocaleVariants
open Intl.Preference (Features)
open Intl.Options (ascii)
open Values (Text)

inductive Expected where
  | missing | string (s : Text) | boolean (b : Bool)
  deriving Lean.ToExpr, Repr

def Expected.value : Expected → Objects.Value
  | .missing => .undef
  | .string s => Intl.Preference.str s
  | .boolean b => Intl.Preference.flag b

structure Check where
  site : Site
  expected : Expected
  guarded : Bool := false
  deriving Lean.ToExpr, Repr

structure Group where
  input : Text
  opts : Input
  checks : List Check
  deriving Lean.ToExpr, Repr

structure Program where
  groups : List Group
  errors : List Text := []
  deriving Lean.ToExpr, Repr

def Checked (f : Features) (r : Intl.LocaleVariants.Record) (c : Check) : Prop :=
  (c.guarded = true ∧ c.site.available f = false) ∨
  (c.site.available f = true ∧ ReadFresh r c.site c.expected.value)

def Satisfied (f : Features) (g : Group) : Prop :=
  ∃ r, Initialized f g.input g.opts r ∧ ∀ c ∈ g.checks, Checked f r c

def required (c : Check) : Bool :=
  c.site.available ⟨false,false⟩ || c.guarded

def test (r : Intl.LocaleVariants.Record) (c : Check) :=
  decide (observe r c.site = c.expected.value)

def check (both : Bool) (g : Group) :=
  !g.checks.isEmpty &&
  (both || (free (bag g.opts) && g.checks.all required)) &&
  match build full g.input g.opts with
  | none => false
  | some r => g.checks.all (test r)

def Permitted (both : Bool) (f : Features) := both = true → f = full

theorem eligible {both f} (ok : Permitted both f) {c : Check}
    (h : both = true ∨ required c = true) :
    c.site.available f = false → c.guarded = true := by
  intro off
  have yes : ∀ site : Site, site.available full = true := by
    intro site
    cases site with
    | get s =>
      cases s with
      | field k => cases k <;> rfl
      | numeric => rfl
    | _ => rfl
  rcases h with yesBoth | req
  · rw [ok yesBoth,yes] at off; contradiction
  · rw [required,Bool.or_eq_true] at req
    rcases req with on | guardOn
    · cases c with
      | mk site _ _ =>
        cases site with
        | get s =>
          cases s with
          | field k => cases k <;> solve | cases on | cases off
          | numeric => cases on
        | _ => cases off
    · exact guardOn

theorem satisfied {both g} (ok : check both g = true)
    (f : Features) (permits : Permitted both f) : Satisfied f g := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
  have answer := ok.2
  cases exec : build full g.input g.opts with
  | none => rw [exec] at answer; contradiction
  | some r =>
    have equal : build f g.input g.opts = some r := by
      rcases ok.1.2 with yes|neutral
      · rw [permits yes];exact exec
      · rw [independent neutral.1];exact exec
    refine ⟨r,built equal,?_⟩
    rw [exec] at answer
    change g.checks.all (test r) = true at answer
    intro c mem
    have good := (checked_all _ _).mp answer c mem
    cases cap : c.site.available f with
    | false =>
      have allows : both = true ∨ required c = true :=
        ok.1.2.imp_right fun p => (checked_all _ _).mp p.2 c mem
      exact .inl ⟨eligible permits allows cap,cap⟩
    | true =>
      refine .inr ⟨cap,?_⟩
      have eq : observe r c.site = c.expected.value := of_decide_eq_true good
      rw [← eq];intro S; exact readFresh r c.site (S:=S)

end JsProof.Test262.IntlLocaleVariants
