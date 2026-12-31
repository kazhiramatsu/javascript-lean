import Test262FunctionFinallyReturnObserve
import Test262FunctionAliasChunk

/-! The lexer carries line boundaries through block comments. A missing semicolon is accepted only after the reassignment and before the next statement on a new line. -/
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

abbrev lexAll := FunctionAlias.lex

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none
  | _,_ => none

def close : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "assert",true⟩::t => some (⟨.word "assert",true⟩::t)
  | ⟨.word "var",true⟩::t => some (⟨.word "var",true⟩::t)
  | _ => none

def falseTest : Tokens → Option Tokens
  | ⟨.word "false",_⟩::t
  | ⟨.number 0,_⟩::t => some t
  | _ => none

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def wanted (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t := ts | none
  return (n,← take [.rp,.semi] t)

def direct (ts : Tokens) : Option (Test × Tokens) := do
  let (n,t) ← wanted (← take [.word "f",.lp,.rp,.comma] (← same ts))
  return (.returns n,t)

def handler (ts : Tokens) : Option (Test × Tokens) := do
  let t ← take [.word "var",.word "caught",.eq,.word "false",.semi,
    .word "try",.lc,.word "f",.lp,.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let (n,t) ← wanted (← take [.word "e",.comma] (← same t))
  let t ← take [.word "caught",.eq,.word "true",.semi,.rc] t
  return (.caught n,← take [.word "caught",.comma,.word "true",.rp,.semi] (← same t))

end JsProof.Test262.FunctionFinallyReturn
