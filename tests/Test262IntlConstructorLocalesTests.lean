import Test262Reflexivity
import Test262IntlConstructorLocales

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlConstructorLocales.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.ConstructorLocales
open Intl.Filter (Choice)

example : (Input.array [ascii "EN",ascii "en"]).request = some [ascii "en"] := by kernel_rfl
example : (Input.array [ascii "en",ascii "EN"]).request = some [ascii "en"] := by kernel_rfl
example : Requested (.sized false) [] := requested rfl
example : Requested (.sized true) [ascii "de"] := requested rfl
example : Requested (.missing true) [] := requested rfl
example : Requested (.missing false) [] := requested rfl

def single (k : Input) (tag : String) : Row := ⟨k,some [ascii tag]⟩
example : (single (.sized false) "de").valid .duration = false := by kernel_rfl
example : (single (.sized true) "de").valid .duration = true := by kernel_rfl
example : (single (.array [ascii "xyz",ascii "ar"]) "ar").valid .segmenter = true := by kernel_rfl
example : (single (.array [ascii "xyz",ascii "ar"]) "xyz").valid .segmenter = false := by kernel_rfl
example : (single (.array [ascii "en-GB-oed"]) "en").valid .relative = false := by kernel_rfl
example : (single (.array [ascii "x-private"]) "en").valid .list = false := by kernel_rfl
example : observed .list [ascii "xyz",ascii "ar"] = false := by kernel_rfl

example : ¬Matches .segmenter ⟨[],fun _ _ => none⟩ := by
  intro bad
  have eq := bad .lookup [ascii "sr"] rfl
  cases eq

example : Bad.oed.Rejected .segmenter := abrupt _ _
example : Bad.privateUse.Rejected .relative := abrupt _ _

def head (sep : String) :=
  (do
    let .ok ts := lexAll ("const defaultLocale=new Intl.DurationFormat().resolvedOptions().locale;" ++
      "const matchers=['lookup','best fit']" ++ sep ++ "const tests=[];") | none
    Read.introTokens ts : Option (Family × Tokens)).isSome

example : head "/*\n*/" = true := by kernel_rfl
example : head " " = false := by kernel_rfl

def endAccepted (s : String) : Bool :=
  match lexAll (s ++ "},name);}}") with
  | .ok ts => (Read.callbackEnd ts).any List.isEmpty
  | _ => false

example : endAccepted "" = true := by kernel_rfl
example : endAccepted ";" = true := by kernel_rfl
example : endAccepted "extraCall();" = false := by kernel_rfl
example : endAccepted "; unexpected" = false := by kernel_rfl

def narrow (v : String) :=
  (do
    let .ok ts := lexAll ("[{0:'DE',length:1}," ++ v ++ ",'case'],") | none
    Read.row .segmenter ts : Option (Row × Tokens)).isSome
example : narrow "['de']" = true := by kernel_rfl
example : narrow "'de'" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlConstructorLocales.passBoth
end JsProof.Test262.IntlConstructorLocales.Checks
