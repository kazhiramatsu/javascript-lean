import Test262IntlCanonicalPowerRead
import Test262IntlCanonicalPowerAccessor
import Test262IntlCanonicalPowerCount
import Test262IntlLanguageTagsSite

/-!
Use the typed throwing and successful paths of the same traversal.
The nonzero counterfactual and equivalent zero condition concern the
single implementation-dependent step. No locale availability,
display names or exception-message strings are assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open Intl.Canonical (canonical)
open Intl.Canonical.Effect (accessor)
open Objects.Compound.Power (Engine ExactAt)
open ArraySearch (toLength truncate)

def verify (p : Program) := decide (canonical p.tag = some p.expected)

structure Ordinary (a b x : Text) : Prop where
  static : IntlLanguageTags.Static
  singleton : accessor (Length.before (Length.single a)) Assign.lengthKey =
    some (.normal (.object 3),Length.start (Length.single a))
  source : accessor (Length.before (Length.pair a b)) Assign.lengthKey =
    some (.normal (.object 3),Length.start (Length.pair a b))
  marker : Length.Raised a
  string : Done (Length.api Length.oneText) (Length.start (Length.pair a b))
    (Length.first (Length.pair a b)) [x]
  fractional : JSONDecimal.Converts ⟨false,13,-1⟩ tenth ∧
    Done (Length.api (Length.num tenth)) (Length.start (Length.pair a b))
      (Length.first (Length.pair a b)) [x]
  reads : (Length.first (Length.pair a b)).extra =
    [.length,.call 6 (.object 3) [],.has 0,.read 0]
  symbol : Length.Failed (Length.pair a b)
  infinite : Done (Length.api (Length.num .negInfinity)) (Length.start (Length.pair a b))
    (Length.called (Length.pair a b)) []

structure Findings (p : Program) : Prop where
  earlier : Ordinary p.tag p.spare p.expected
  accessor : ∀ n, accessor (Power.home n) (Assign.indexKey 0) =
    some (.normal (.object 3),Power.start n)
  iff_safe : ∀ e, Power.Successful (answer e) ↔ Safe (answer e)
  exact_safe : ∀ e : Engine, ExactAt e 2 32 → Power.Successful (answer e)
  failed : ∀ n, toLength (truncate n) ≠ 0 → Power.Thrown n
  control : ¬ Power.Successful .posZero
  last : ∀ e, Safe (answer e) → Power.Successful (answer e) ∧ Count.Observed

theorem verified {p} (ok : verify p = true) : Findings p := by
  rw [verify,decide_eq_true_eq] at ok
  exact ⟨⟨IntlLanguageTags.available,Length.readSingle _,Length.readPair _ _,Length.raised _,
    Length.string _ ok,⟨fraction.1,Length.decimal _ ok⟩,rfl,Length.symbol _ _,Length.infinity _ _⟩,
    Power.install,fun _ => Power.successful_iff _,fun e correct =>
      (Power.successful_iff _).mpr (exactSafe e correct),fun _ => Power.thrown,
    Power.not_safe,fun _ safe => ⟨(Power.successful_iff _).mpr safe,Count.observed⟩⟩
end JsProof.Test262.IntlCanonicalPower
