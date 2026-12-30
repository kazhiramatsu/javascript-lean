import Test262Reflexivity
import Test262IntlFallback

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlFallback.Checks
open Objects Values



open GeneratorMeta (ascii)

example : verify .property ⟨.date,.details,description⟩ = true := by kernel_rfl
example : verify .realm ⟨.number,.details,description⟩ = false := by kernel_rfl
example : verify .realm ⟨.date,.distinct (ascii "same"),description⟩ = false := by kernel_rfl
example : verify .base ⟨.number,.proxy (ascii "object"),description⟩ = false := by kernel_rfl
example : verify .base ⟨.number,.proxy (ascii "symbol"),description⟩ = true := by kernel_rfl
example : verify .base ⟨.number,.someKey,(ascii "not legacy")⟩ = false := by kernel_rfl
example (p : Program) (which : Variant) : ¬ Passed false which p := by
  intro h
  cases impliesEnabled h

def inner (s : String) := do
  let .ok ts := lexAll s | none
  Read.inspect false ts

example : inner "const fallbackDTF=Intl.DateTimeFormat.call(Object.create(Intl.DateTimeFormat.prototype));const symbolProps=Object.getOwnPropertySymbols(fallbackDTF);symbolProps.find((sym)=>sym.description==='X');" =
    some (ascii "X",[]) := by kernel_rfl
example : inner "const fallbackDTF=Intl.DateTimeFormat.call(Object.create(Intl.NumberFormat.prototype));const symbolProps=Object.getOwnPropertySymbols(fallbackDTF);symbolProps.find((sym)=>sym.description==='X');" =
    none := by kernel_rfl

def matcher (s : String) := do
  let .ok ts := lexAll s | none
  Read.predicate "x" ts

example : matcher "((x) => x.description === 'ok')" = some (ascii "ok",[]) := by kernel_rfl
example : matcher "((x)\n => x.description === 'ok')" = none := by kernel_rfl
example : matcher "((x) => y.description === 'ok')" = none := by kernel_rfl
example : Read.raw (bytes "inner`x") = some (ascii "inner",bytes "x") := by kernel_rfl
example : Read.raw (bytes "${x}`") = none := by kernel_rfl
example : Read.raw (bytes "\\n`") = none := by kernel_rfl
example : Read.raw (bytes "a\r`") = none := by kernel_rfl
example : Read.raw (bytes "incomplete") = none := by kernel_rfl
example : (lexAll "$262.createRealm()") =
    .ok [⟨.word "$262",false⟩,⟨.dot,false⟩,⟨.word "createRealm",false⟩,
      ⟨.lp,false⟩,⟨.rp,false⟩] := by kernel_rfl

#print axioms JsProof.Test262.IntlFallback.passBoth
#print axioms JsProof.Test262.IntlFallback.disabled
#print axioms JsProof.Test262.IntlFallback.Trap.completed
end JsProof.Test262.IntlFallback.Checks
