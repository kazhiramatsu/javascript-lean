import Test262Reflexivity
import Test262IntlAvailable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlAvailable.Checks
open Objects Values




open Intl.Availability
open Intl.Options (ascii)
open Intl.Filter (Choice)

def en := ascii "en"

example : Singletons (fun _ t => decide (t = en)) .absent en true := by
  exact ⟨rfl,fun _ => rfl⟩
example : ¬ Singletons (fun _ _ => true) .lookup en true := by
  intro bad
  have bad' := bad.2 rfl
  cases bad'
example : ¬ Singletons (fun _ _ => false) .fit en false := by
  intro bad
  cases bad.1
example : ¬ Separate zxx true := fun bad => bad rfl rfl
example : ¬ Stable (fun _ => some en) en true := by
  intro bad
  have eq := bad.2 rfl
  cases eq

def accepted (helper : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok t => match parse t with
    | some p => verify helper p
    | none => false
  | _ => false

def simple := "assert.sameValue(typeof Intl.DurationFormat.supportedLocalesOf,'function'); const defaultLocale = new Intl.DurationFormat().resolvedOptions().locale;const notSupported = 'zxx'; const requestedLocales=[defaultLocale,notSupported]; const supportedLocales=Intl.DurationFormat.supportedLocalesOf(requestedLocales); assert.sameValue(supportedLocales.length,1);assert.sameValue(supportedLocales[0],defaultLocale);"
example : accepted false simple = true := by kernel_rfl
example : accepted true simple = false := by kernel_rfl

def single (key : String) := "testWithIntlConstructors(function(Constructor){var defaultLocale=new Constructor().resolvedOptions().locale; var supportedLocales=Constructor.supportedLocalesOf([defaultLocale]); assert.notSameValue(supportedLocales.indexOf(" ++ key ++ "), -1);});"
example : accepted true (single "defaultLocale") = true := by kernel_rfl
example : accepted true (single "other") = false := by kernel_rfl

#print axioms JsProof.Test262.IntlAvailable.passBoth
end JsProof.Test262.IntlAvailable.Checks
