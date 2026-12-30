import Test262Reflexivity
import Test262UsingSyntax

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingSyntax.Checks
open Objects Values



def recognises (a sloppy : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify a sloppy)
  | _ => false

example : recognises false true
    "{using/*\n*/let='a'; assert(typeof let==='string'); var using, let;}" = true := by kernel_rfl
example : recognises true true
    "asyncTest(async function(){await using\nlet='b'; assert(typeof let==='string'); var using,let;});" = true := by kernel_rfl
example : recognises false false "var using=[],x=0; {using\n[x]=null;}" = true := by kernel_rfl
example : recognises true false
    "var using=[],x=0; asyncTest(async function(){await using\n[x];});" = true := by kernel_rfl
example : recognises false true
    "{using/**/let='a';assert(typeof let==='string');var using,let;}" = false := by kernel_rfl
example : recognises false true
    "{using\nlet='a';assert(typeof let==='number');var using,let;}" = false := by kernel_rfl
example : recognises false false
    "{using\nlet='a';assert(typeof let==='string');var using,let;}" = false := by kernel_rfl
example : recognises false false
    "var using=[],x=0; {using[x]=undefined;}" = false := by kernel_rfl
example : recognises false false
    "var using=[],x=1; {using[x]=null;}" = false := by kernel_rfl
example (h : Pass a true true src) : False := by cases h.1 rfl

#print axioms JsProof.Test262.UsingSyntax.passBoth
#print axioms JsProof.Test262.UsingSyntax.passSloppy
end JsProof.Test262.UsingSyntax.Checks
