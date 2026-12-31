import Test262FunctionProxyMetadataCommand

/-! Both sections consume all executable tokens. A read of the old bound variable before a fresh binding is unsupported in the isolated suffix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def parse (ts : Tokens) : Option Program := do
  let (header,t) ← prefixAt ts
  if t.isEmpty then return ⟨header,[]⟩
  let t ← take [.word "var",.word "fun",.eq,.word "function",.lp,.rp,.lc,.rc,.semi] t
  let suffix ← tail 48 t
  guard (independent suffix)
  return ⟨header,suffix⟩

end JsProof.Test262.FunctionProxyMetadata
