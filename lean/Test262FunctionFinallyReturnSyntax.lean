import Test262FunctionFinallyReturnTokens

/-! Recursive parsing accepts one statement per braced block, or an empty block. Only the empty handler may swallow an inner throw. A do statement always has a statically false test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)
open JsProof.Test262.Runtime (Lexeme Tokens)

def statement : Nat → Bool → Tokens → Option (Statement × Tokens)
  | 0,_,_ => none
  | _+1,true,⟨.rc,line⟩::t => some (.empty,⟨.rc,line⟩::t)
  | _+1,_,⟨.word "return",_⟩::⟨.number n,false⟩::⟨.semi,_⟩::t => some (.ret n,t)
  | _+1,_,⟨.word "throw",_⟩::⟨.number n,false⟩::⟨.semi,_⟩::t => some (.raise n,t)
  | _+1,_,⟨.word "break",_⟩::⟨.semi,_⟩::t => some (.stop false,t)
  | _+1,_,⟨.word "break",_⟩::⟨.word "L",false⟩::⟨.semi,_⟩::t => some (.stop true,t)
  | _+1,_,⟨.word "continue",_⟩::⟨.semi,_⟩::t => some (.skip,t)
  | k+1,_,⟨.word "L",_⟩::⟨.colon,_⟩::t => do
    let (s,t) ← statement k false t
    return (.marked s,t)
  | k+1,_,⟨.word "do",_⟩::t => do
    let (s,t) ← statement k false t
    let t ← falseTest (← take [.word "while",.lp] t)
    return (.once s,← take [.rp,.semi] t)
  | k+1,_,⟨.word "try",_⟩::⟨.lc,_⟩::t => do
    let (s,t) ← statement k true t
    let t ← take [.rc] t
    if let ⟨.word "finally",_⟩::⟨.lc,_⟩::t := t then
      let (f,t) ← statement k true t
      return (.cleanup s f,← take [.rc] t)
    return (.handle s,← take [.word "catch",.lp,.word "e",.rp,.lc,.rc] t)
  | _,_,_ => none

end JsProof.Test262.FunctionFinallyReturn
