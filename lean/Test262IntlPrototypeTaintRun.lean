import Test262IntlPrototypeTaintRead
import ObjectIntlPrototypeTaintResolve
import Test262IntlIgnoredRun

/-!
Pin the exact setter adaptation count and all helper callbacks. Constructor and resolvedOptions results use the observable projections from the object model. All accepted default locale spellings are quantified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrototypeTaint
open Values Objects


open Intl.PrototypeTaint
open Intl.Ignored (Owner roster)
open Intl.Options (field)
open Intl.Locales (text)

def count (p : Program) := if p.target.isSome then 1 else 6

def verify (p : Program) :=
  decide (p.owners.length = count p) && decide ((expanded p.taint).length = 5 * p.taint.length)

structure Passed (p : Program) : Prop where
  constructors : p.owners.length = count p
  callback : p.target = none → p.owners = roster ∧ IntlIgnored.Iterates
  adaptations : (expanded p.taint).length = 5 * p.taint.length
  tainted : Completed {} 3 (slots p.taint) (root p.taint)
  shadows : ∀ name ∈ p.taint, ∃ j, (root p.taint).own (field name) = some (trap j)
  writes : ∀ key v, DefinedOwn p.taint key v
  all : ∀ s ∈ p.owners, ∀ (m : Matcher) (host : Text), accepted host = true →
    Exposed s p.taint p.explicit m host
  checked : ∀ m host, accepted host = true →
    let r := resolve m p.explicit host []
    DefinedOwn p.taint localeKey (text r) ∧ Intl.Canonical.Admitted r r ∧
      (p = .omitted → index r = -1)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_,ok.2,installed _,fun name mem =>
    (installed _).inherited _ (original mem),definedOwn _,fun _ _ _ _ valid =>
    exposed _ _ _ _ valid,?_⟩
  · intro none
    exact ⟨by rw [Program.owners,none],IntlIgnored.iterates⟩
  · intro m host valid
    rw [emptyResolution]
    exact ⟨definedOwn ..,(recognized valid).canonical,fun _ => (recognized valid).absent⟩

end JsProof.Test262.IntlPrototypeTaint
