import Test262FunctionBodyConversionTokens

/-! A line terminator before the arrow or following throw is prohibited. The helper receives exactly the closure and a primitive expectation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def parse (ts : Tokens) : Option Program := do
  let (mode,t) ← site ts
  let (parts,t) ← parametersAt 12 (← take [.word "Function",.lp] t)
  let t ← take [.lc,.word "toString",.lp,.rp,.lc,.word "throw"] t
  let (v,t) ← FunctionProxyMetadata.value (← tight t)
  let (expected,t) ← FunctionProxyMetadata.value (← take [.semi,.rc,.rc,.rp,.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨mode,parts,v,expected⟩

end JsProof.Test262.FunctionBodyConversion
