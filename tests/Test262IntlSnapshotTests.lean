import Test262Reflexivity
import Test262IntlSnapshot

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSnapshot.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Snapshot

example (f : Family) (d : Payload) :
    (made f).2.nodes.length ≠ (afterwards f false d (made f).2).nodes.length :=
  ((cached f).calls d).distinct
example : (output .relative true (data (ascii "deva"))).own (Intl.Options.field "numberingSystem")
    = some (.fresh (GeneratorMeta.str "deva")) := rfl
example : valid (output .relative true (data []))
    [("locale",some "en-US"),("locale",some "en-US")] = false := by kernel_rfl
example : valid (output .segmenter true (data []))
    [("lineBreakStyle",some "loose")] = false := by kernel_rfl
example : valid (output .segmenter true (data [])) [("lineBreakStyle",none)] = true := rfl
example : valid (output .list true (data [])) [("style",none)] = false := by kernel_rfl
example : verify true ⟨.segmenter,false⟩ = false := rfl
example : verify false ⟨.list,false⟩ = true := rfl
example : verify true ⟨.relative,true⟩ = true := rfl

def test (body : String) : Bool :=
  match lexAll body with
  | .ok t => (parse t).isSome
  | _ => false

def cache (first : String) (relation : String) :=
  first ++ "const options1=s.resolvedOptions();const options2=s.resolvedOptions();" ++
  "assert." ++ relation ++ "(options1,options2,'fresh');"
example : test (cache "const s = new Intl.Segmenter('en-us');" "notSameValue") = true := by kernel_rfl
example : test (cache "const s = new Intl.Segmenter('en-us');" "sameValue") = false := by kernel_rfl
example : test (cache "const s = new Intl.ListFormat('en-us');" "notSameValue") = false := by kernel_rfl
#print axioms JsProof.Test262.IntlSnapshot.passBoth
end JsProof.Test262.IntlSnapshot.Checks
