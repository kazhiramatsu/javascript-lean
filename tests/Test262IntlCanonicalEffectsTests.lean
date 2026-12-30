import Test262Reflexivity
import Test262IntlCanonicalEffects

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCanonicalEffects.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.Canonical

def x := ascii "fr-ca"
def y := ascii "FR-CA"
def name := ascii "fr-CA"

example : Change.Effectful x y [name] :=
  Change.effectful (by kernel_rfl) (by decide)
example : verify true (.change x y [name,name]) = false := by kernel_rfl
example : verify true (.change x (ascii "pt") [name,ascii "pt"]) = true := by kernel_rfl
example : verify true (.change x (ascii "pt") [name]) = false := by kernel_rfl
example : verify false (.getter (ascii "en-")) = false := by kernel_rfl
example : verify false (.proxy (ascii "bad_code") []) = true := by kernel_rfl
example : verify false (.reject [ascii "en-us-en-us",ascii "fr-"] [.yes,.num 0,.nullValue]) = true :=
  by kernel_rfl
example : verify false (.reject [ascii "en-US"] [.undef]) = false := by kernel_rfl
example : verify true (.inherit [] x name) = true := by kernel_rfl

def accepts (gap : String) :=
  let code := "var locales={'0':'fr',length:2}; Object.defineProperty(locales,'1'," ++
    "{get:function(){throw" ++ gap ++ "new Test262Error();}});" ++
    "assert.throws(Test262Error,function(){Intl.getCanonicalLocales(locales);});"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify false p
    | none => false
  | _ => false

example : accepts " " = true := by kernel_rfl
example : accepts "\n" = false := by kernel_rfl
example : accepts "/*\n*/" = false := by kernel_rfl
#print axioms JsProof.Test262.IntlCanonicalEffects.passBoth
end JsProof.Test262.IntlCanonicalEffects.Checks
