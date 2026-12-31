import Test262FunctionProxyMetadataReturns

/-! Each statement consumes its semicolon. The only reassigned function counts the fixed parameter before its final rest parameter. -/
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

def command (ts : Tokens) : Option (Action × Tokens) := do
  match ts with
  | ⟨.word "Object",_⟩::_ => edits ts
  | ⟨.word "assert",_⟩::_ => checkAt ts
  | ⟨.word "bound",_⟩::t =>
    return (.rebind,← take [.eq,.word "fun",.dot,.word "bind",.lp,.rp,.semi] t)
  | ⟨.word "fun",_⟩::t =>
    return (.renew,← take [.eq,.word "function",.word "f",.lp,.word "a",.comma,
      .word "...",.word "b",.rp,.lc,.rc,.semi] t)
  | _ => none

def tail : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← command ts
    return a::(← tail n t)

end JsProof.Test262.FunctionProxyMetadata
