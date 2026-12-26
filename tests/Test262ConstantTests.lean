import Test262Constants

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Constants.Tests
open Values

private def checked (source : String) : Bool :=
  match Source.lexAll source with
  | .ok ts => match parse ts with
    | some ss => check ss
    | none => false
  | _ => false

private def frozen (owner key : String) (expr : String := "") : String :=
  "verifyProperty(" ++ owner ++ ",'" ++ key ++ "',{" ++ expr ++
    "writable:false,enumerable:false,configurable:false});"

private def binding (key expr : String) : String :=
  "verifyProperty(this,'" ++ key ++ "',{value:" ++ expr ++
    ",writable:true,enumerable:false,configurable:true});"

theorem global_identity :
    checked (binding "globalThis" "globalThis") = true ∧
    checked (binding "Promise" "Promise") = true ∧
    checked (binding "Promise" "Array") = false ∧
    checked (binding "Promise" "'Promise'") = false ∧
    checked (binding "globalThis" "Object") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem prototype_identity :
    checked (frozen "Iterator" "prototype" "value:Iterator.prototype,") = true ∧
    checked (frozen "Iterator" "prototype" "value:Array.prototype,") = false ∧
    checked (frozen "Iterator" "prototype" "value:Iterator,") = false ∧
    checked (frozen "Proxy" "prototype") = false ∧
    checked (frozen "eval" "prototype") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem construction :
    checked (frozen "Float16Array" "prototype" "value:Object.getPrototypeOf(new Float16Array()),") = true ∧
    checked (frozen "Int8Array" "prototype" "value:Object.getPrototypeOf(new Uint8Array()),") = false ∧
    checked (frozen "Array" "prototype" "value:Object.getPrototypeOf(new Array()),") = false ∧
    checked (frozen "Int8Array" "prototype" "value:Object.getPrototypeOf(new Int8Array(1)),") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem widths :
    checked (frozen "BigInt64Array.prototype" "BYTES_PER_ELEMENT" "value:8,") = true ∧
    checked (frozen "BigInt64Array" "BYTES_PER_ELEMENT" "value:4,") = false ∧
    checked (frozen "Uint8ClampedArray" "BYTES_PER_ELEMENT" "value:1,") = true ∧
    checked (frozen "Array" "BYTES_PER_ELEMENT") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem constants :
    checked (frozen "Math" "SQRT1_2") = true ∧
    checked (frozen "Math" "PI" "value:3,") = false ∧
    checked (frozen "this" "NaN") = true ∧
    checked (frozen "globalThis" "Infinity" "value:0,") = false ∧
    checked (frozen "Number" "MAX_VALUE") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem grammar :
    checked (frozen "Iterator" "prototype" "value:Iterator.prototype,value:0,") = false ∧
    checked (frozen "Iterator" "prototype" "value:Iterator.prototype,get:undefined,") = false ∧
    checked (frozen "Iterator" "prototype" "value:Iterator.prototype,configurable:false,") = false ∧
    checked (binding "Promise" "Promise" ++ ";") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.Constants.Tests

#print axioms JsProof.Test262.Constants.Positive.rounded
#print axioms JsProof.Test262.Constants.Positive.decrement
#print axioms JsProof.Test262.Constants.Positive.different
#print axioms JsProof.Test262.Constants.Slot.different
#print axioms JsProof.Test262.Constants.Slot.reference_value
#print axioms JsProof.Test262.Constants.lookup_path
#print axioms JsProof.Test262.Constants.Reference.constructed
#print axioms JsProof.Test262.Constants.Reference.evaluated
#print axioms JsProof.Test262.Constants.hidden_frozen
#print axioms JsProof.Test262.Constants.frozen_probe
#print axioms JsProof.Test262.Constants.executes
#print axioms JsProof.Test262.Constants.Executes.realized
#print axioms JsProof.Test262.Constants.agrees_iff
#print axioms JsProof.Test262.Constants.Statement.check_iff
#print axioms JsProof.Test262.Constants.completes_iff
#print axioms JsProof.Test262.Constants.pass
#print axioms JsProof.Test262.Constants.Tests.global_identity
#print axioms JsProof.Test262.Constants.Tests.prototype_identity
#print axioms JsProof.Test262.Constants.Tests.construction
#print axioms JsProof.Test262.Constants.Tests.widths
#print axioms JsProof.Test262.Constants.Tests.constants
#print axioms JsProof.Test262.Constants.Tests.grammar
