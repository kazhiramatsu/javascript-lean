import Test262Reflexivity
import Test262IntlPoisonTarget

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPoisonTarget.Checks
open Objects Values



open GeneratorMeta (ascii)

example : verify ⟨.display,true,ascii "prototype"⟩ = true := by kernel_rfl
example : verify ⟨.segmenter,false,ascii "constructor"⟩ = false := by kernel_rfl

def read (before after err : String) := Id.run do
  let code := "const custom=new Proxy(new Function(" ++ before ++ "),{get(target,key){if(key==='prototype'){throw " ++ err ++ "new Test262Error();}return target[key];}});assert.throws(Test262Error,() => {Reflect.construct(Intl." ++ after ++ ",[],custom);});"
  let .ok ts := lexAll code | return false
  let some p := parse ts | return false
  return verify p

example : read "" "DisplayNames" "" = true := by kernel_rfl
example : read "''" "DisplayNames" "" = false := by kernel_rfl
example : read "" "Segmenter" "/*\n*/" = false := by kernel_rfl
example : read "" "Locale" "" = false := by kernel_rfl
example (k : Kind) : Reflects k (fun _ _ _ => none) := (raisedHere k).propagated _
example (k : Kind) : Reflects k (fun _ _ h => some (.typeError,h)) := (raisedHere k).propagated _
example : Intl.Service.display.requiresNew = true := rfl
example : Intl.Request.omitted.allowed .display = false := rfl

#print axioms JsProof.Test262.IntlPoisonTarget.passBoth
#print axioms JsProof.Objects.Intl.Allocate.abrupt
#print axioms JsProof.Objects.Intl.Allocate.ordinary_agrees
end JsProof.Test262.IntlPoisonTarget.Checks
