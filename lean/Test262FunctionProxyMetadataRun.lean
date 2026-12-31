import Test262FunctionProxyMetadataRead

/-! Each success gives the proxy forwarding, own-property probe and reads in order. The event list cannot be fabricated by the ordinary suffix. -/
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

theorem event_order {p} (ok : check p = true) :
    ∃ i s, BoundTransport.Bound (operations p.header.traps) 10 0 world (.normal i,s) ∧
      s.extra = [.proto,.describe,.readLength,.readName] := by
  obtain ⟨_,i,s,_,ran,trace,_⟩ := (verified ok).2.2.1
  exact ⟨i,s,ran,trace⟩

end JsProof.Test262.FunctionProxyMetadata
