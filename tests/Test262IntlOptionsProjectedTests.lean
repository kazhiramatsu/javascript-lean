import Test262Reflexivity
import Test262IntlOptionsProjected

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlOptionsProjected.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.OptionsProjected
open Intl.Options.Choice (Input)

def arg (s : String) := Input.string (ascii s)
def success (v : String) := Claim.field (some true) (some (ascii v))
def missing := Claim.field (some false) none

example : check false ⟨.compact .standard,arg "long",missing⟩ = true := by kernel_rfl
example : check false ⟨.compact .engineering,arg "long",success "long"⟩ = false := by kernel_rfl
example : check false ⟨.compact .compact,.missing,success "short"⟩ = true := by kernel_rfl
example : check false ⟨.unit .percentStyle,arg "long",missing⟩ = true := by kernel_rfl
example : check false ⟨.unit .percentUnit,arg "long",missing⟩ = false := by kernel_rfl
example : check false ⟨.unit .decimal,.string (383 :: ascii "hort"),.range⟩ = true := by kernel_rfl
example : check false ⟨.unit .decimal,.string (383 :: ascii "hort"),missing⟩ = false := by kernel_rfl
example : check false ⟨.currency false,.method (ascii "name"),missing⟩ = true := by kernel_rfl
example : check false ⟨.currency false,.method (ascii "Name"),missing⟩ = false := by kernel_rfl
example : check false ⟨.currency false,.method (ascii "Name"),.range⟩ = true := by kernel_rfl
example : check false ⟨.currency true,.method (ascii "name"),success "name"⟩ = true := by kernel_rfl
example : check false ⟨.rounding true,.missing,success "halfExpand"⟩ = true := by kernel_rfl
example : check false ⟨.style,.method (ascii "currency"),success "currency"⟩ = false := by kernel_rfl
example : check true ⟨.sign,arg "negative",.probe (ascii "negative")⟩ = true := by kernel_rfl
example : check false ⟨.sign,arg "negative",.probe (ascii "negative")⟩ = false := by kernel_rfl
example : verify false ⟨false,[]⟩ = false := by kernel_rfl

def tested (s : String) (flag : Bool) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return verify flag p

def demo (v e : String) := "const nf = new Intl.NumberFormat([], { signDisplay: '" ++ v ++
  "', }); const resolvedOptions = nf.resolvedOptions(); " ++
  "verifyProperty(resolvedOptions, 'signDisplay', {value:'" ++ e ++
  "', writable:true,enumerable:true,configurable:true});"

example : tested (demo "exceptZero" "exceptZero") true = true := by kernel_rfl
example : tested (demo "auto" "always") true = false := by kernel_rfl
example : tested (demo "always" "always" ++ "unseen();") true = false := by kernel_rfl
example : tested (demo "never" "never") false = false := by kernel_rfl

def argOk (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some (.method _,[]) := IntlChoice.Read.input ts | return false
  return true

example : argOk "{toString(){return 'name';}}" = true := by kernel_rfl
example : argOk "{toString(){return\n 'name';}}" = false := by kernel_rfl


def roundTrip (empty : Bool) (s : String) : Option Query := do
  let .ok ts := lexAll s | none
  let (q,[]) ← Read.rounding empty ts | none
  return q
example : roundTrip true "options=new Intl.NumberFormat([],{}).resolvedOptions(); assert.sameValue(options.roundingMode,'floor','default');" =
    some ⟨.rounding true,.missing,.field none (some (ascii "floor"))⟩ := by kernel_rfl

def escaped := "'\\u017Fhort'"
example : (do
    let .ok ts := lexAll escaped | none
    let (t,[]) ← Read.text ts | none
    pure t : Option Text) = some (383::ascii "hort") := by kernel_rfl

def hiddenDemo (expectPresent : Bool) :=
  "for(const notation of [undefined,'standard','scientific','engineering']){" ++
  "for(const value of ['short','short',undefined]) {" ++
  "const nf=new Intl.NumberFormat([],{notation,compactDisplay:value});" ++
  "const resolvedOptions=nf.resolvedOptions();" ++
  "assert.sameValue('compactDisplay' in resolvedOptions," ++ (if expectPresent then "true" else "false") ++
  ");assert.sameValue(resolvedOptions.compactDisplay,undefined);}}"
example : tested (hiddenDemo false) false = true := by kernel_rfl
example : tested (hiddenDemo true) false = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.OptionsProjected.evaluated
#print axioms JsProof.Test262.IntlOptionsProjected.passBoth
end JsProof.Test262.IntlOptionsProjected.Checks
