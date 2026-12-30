import Test262IntlLocaleVariantsCheck

/-!
Prove all checks from a single execution per group. For the profile
requiring both optional locale keywords, every other capability choice
must instead fail at the second constructor's first assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleVariants
open Values Objects


open Intl.LocaleVariants
open Intl.Preference (Features)

def mismatch (f : Features) (g : Group) :=
  match build f g.input g.opts, g.checks with
  | some r,⟨.showTag,.string tag,false⟩::_ => decide (r.render ≠ tag)
  | _,_ => false

def counter (f : Features) (p : Program) :=
  match p.groups with
  | a::b::_ => check false a && mismatch f b
  | _ => false

def Failure (f : Features) (p : Program) : Prop :=
  ∃ a b rest r tag cs,
    p.groups = a::b::rest ∧ Satisfied f a ∧
    Initialized f b.input b.opts r ∧ b.checks = ⟨.showTag,.string tag,false⟩::cs ∧
    ReadFresh r .showTag (Intl.Preference.str r.render) ∧ r.render ≠ tag

theorem failure {f p} (bad : counter f p = true) : Failure f p := by
  unfold counter at bad
  split at bad
  next a b tail rows =>
    rw [Bool.and_eq_true] at bad
    have wrong := bad.2
    unfold mismatch at wrong
    split at wrong
    next r tag cs initialized contents =>
      exact ⟨a,b,tail,r,tag,cs,rows,satisfied bad.1 f (fun no => by cases no),
        built initialized,contents,fun {S} => readFresh r .showTag (S:=S),of_decide_eq_true wrong⟩
    next => contradiction
  next => contradiction

def robust (p : Program) := counter ⟨false,false⟩ p && counter ⟨true,false⟩ p &&
  counter ⟨false,true⟩ p

theorem converse {p} (ok : robust p = true) (f : Features) (bad : f ≠ full) :
    Failure f p := by
  rw [robust,Bool.and_eq_true,Bool.and_eq_true] at ok
  cases f with | mk k n =>
    cases k <;> cases n
    · exact failure ok.1.1
    · exact failure ok.2
    · exact failure ok.1.2
    · exact False.elim (bad rfl)

def verify (both : Bool) (p : Program) :=
  !p.groups.isEmpty && p.groups.all (check both) &&
    p.errors.all Intl.Locales.malformed && (!both || robust p)

structure Passed (both : Bool) (p : Program) : Prop where
  nonempty : p.groups.isEmpty = false
  completed : ∀ f : Features, Permitted both f → ∀ g ∈ p.groups, Satisfied f g
  malformed : ∀ tag ∈ p.errors, Intl.LocaleEntry.RangeFailure tag
  missing : both = true → ∀ f : Features, f ≠ full → Failure f p

theorem verified {both p} (ok : verify both p = true) : Passed both p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    checked_all,checked_all,Bool.or_eq_true] at ok
  refine ⟨ok.1.1.1,fun f allow _ hit => satisfied (ok.1.1.2 _ hit) f allow,
    fun _ hit => Intl.LocaleEntry.rejected (ok.1.2 _ hit),?_⟩
  intro yes
  rcases ok.2 with no|ready
  · rw [yes] at no;contradiction
  · exact converse ready

end JsProof.Test262.IntlLocaleVariants
