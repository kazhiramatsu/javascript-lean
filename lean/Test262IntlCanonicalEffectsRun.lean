import Test262IntlCanonicalEffectsReject
import Test262IntlCanonicalEffectsRead
import Test262IntlLanguageTagsSite
import ObjectIntlCanonicalGetter
import ObjectIntlCanonicalProxy
import ObjectIntlCanonicalChanged
import ObjectIntlCanonicalBox

/-!
Every observation is selected by the program syntax and the active
include list. In the conversion test the expected result is compared
against the two visited tags after canonicalization and deduplication.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Canonical (collect canonical)
open Symbols (firstFree)

def check : Program → Bool
  | .reject xs ys => checkErrors xs ys
  | .getter s => (canonical s).isSome
  | .proxy _ _ => true
  | .change a b expected => decide (expected.length ≤ Arrays.maxLength) &&
      decide (collect [] [a,b] = some expected)
  | .inherit _ tag expected => decide (canonical tag = some expected)

structure Boxed (d tag expected : Text) : Prop where
  missing : ∀ self, Intl.Canonical.run Intl.Canonical.Box.ops Intl.Filter.before self .undef =
    some (Intl.Canonical.normal 5 Intl.Filter.before [])
  ordinary : ∀ p, Intl.Canonical.Box.Empty p
  fresh : Symbols.reserve (.localId 0 (some d)) [] = (firstFree,[.localId 0 (some d)])
  changed : Intl.Canonical.Box.Inherited tag expected

def Observed : Program → Prop
  | .reject xs ys => Errors xs ys
  | .getter s => Intl.Canonical.Getter.Raised s
  | .proxy a b => Intl.Canonical.Trap.Raised (Intl.Canonical.Trap.initial a b)
  | .change a b expected => Intl.Canonical.Change.Effectful a b expected
  | .inherit d tag expected => Boxed d tag expected

def verify (helpers : Bool) (p : Program) := decide (helpers = p.helper) && check p

structure Passed (helpers : Bool) (p : Program) : Prop where
  included : helpers = p.helper
  static : IntlLanguageTags.Static
  observed : Observed p

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,IntlLanguageTags.available,?_⟩
  have good := ok.2
  cases p with
  | reject xs ys => exact errors good
  | getter s =>
    cases c : canonical s with
    | none => rw [check,c] at good; cases good
    | some name => exact Intl.Canonical.Getter.raised c
  | proxy a b => exact Intl.Canonical.Trap.raised a b
  | change a b expected =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at good
    exact Intl.Canonical.Change.effectful good.2 good.1
  | inherit d tag expected =>
    rw [check,decide_eq_true_eq] at good
    exact (⟨Intl.Canonical.Box.undefined,Intl.Canonical.Box.empty,rfl,
      Intl.Canonical.Box.inherited good⟩ : Boxed d tag expected)

end JsProof.Test262.IntlCanonicalEffects
