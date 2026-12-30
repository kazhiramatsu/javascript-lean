import Test262Reflexivity
import Test262IntlSupportedDefault

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSupportedDefault.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.ResolvedRequest (Resolution response Response)
open Intl.ResolvedRequest.Taint (home)
open Intl.Canonical (canonical)

def d : Resolution := ⟨ascii "fr-ca",ascii "fr-CA",canonical,rfl,by kernel_rfl,rfl⟩

example : d.subset .lookup (fun _ _ => false) = [] := by kernel_rfl
example : d.subset .fit (fun _ _ => true) = [d.name] := by kernel_rfl
example (m : Intl.Filter.Match) : Response d 4294967294 (home true) .lookup m :=
  response d (by decide) _ _ _
example : verify (.tainted [ascii "lookup",ascii "best fit"]) = true := by kernel_rfl
example : verify (.tainted [ascii "Lookup"]) = false := by kernel_rfl

def accepts (k : String) (n : String) :=
  let code := "taintArray();testWithIntlConstructors(function(Constructor){" ++
    "var defaultLocale=new Constructor().resolvedOptions().locale;" ++
    "var canonicalized=Constructor.supportedLocalesOf([defaultLocale," ++ k ++ "]);" ++
    "assert.sameValue(canonicalized.length>" ++ n ++ ",false);});"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : accepts "defaultLocale" "1" = true := by kernel_rfl
example : accepts "'de'" "1" = false := by kernel_rfl
example : accepts "defaultLocale" "0" = false := by kernel_rfl
#print axioms JsProof.Test262.IntlSupportedDefault.passBoth
end JsProof.Test262.IntlSupportedDefault.Checks
