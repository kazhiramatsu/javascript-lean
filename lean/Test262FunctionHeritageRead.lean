import Test262FunctionHeritageCheck
import Test262FunctionAliasChunk

/-! Only the bug label and the passive assertion message are discarded. Every supported script ends in the same assertion structure. The scanner preserves line boundaries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

abbrev lexAll := FunctionAlias.lex

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def tight : Tokens → Option Tokens
  | ⟨k,false⟩::ts => some (⟨k,false⟩::ts)
  | _ => none

def startOf (ts : Tokens) : Option Tokens := do
  let ⟨.number _,_⟩::t ← take [.word "var",.word "BUGNUMBER",.eq] ts | none
  let ⟨.str _,_⟩::t ← take [.semi,.word "var",.word "summary",.eq] t | none
  take [.semi] t

def assertion (ts : Tokens) : Option Unit := do
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "expect",.comma,
    .word "actual",.comma,.word "summary",.rp,.semi] ts | none
  return ()

def truth : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

end JsProof.Test262.FunctionHeritage
