import Test262FunctionLiteralClosureFields

/-! A nested function can return the self-name or the enclosing missing parameter. Every return operand is checked for a leading line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)
open FunctionHeritage (take tight startOf assertion)

abbrev lexAll := FunctionHeritage.lexAll

inductive Program where
  | named (pick : Pick) (expected : Text)
  | callback (p : Invocation)
  | literal (p : Layout)
  deriving Lean.ToExpr

def returning (ts : Tokens) : Option Tokens := do
  tight (← take [.word "return"] ts)

def nested (ts : Tokens) : Option Program := do
  let t ← returning (← take [.word "function",.word "f",.lp,.rp,.lc] ts)
  let t ← returning (← take [.word "function",.word "g",.lp,.word "a",.rp,.lc] t)
  let t ← returning (← take [.word "function",.lp,.rp,.lc] t)
  let (pick,t) ← if let some t := take [.word "a"] t then pure (Pick.formal,t)
    else do pure (Pick.selfName,← take [.word "g"] t)
  let t ← take [.semi,.rc,.lp,.rp,.semi,.rc,.lp,.rp,.semi,.rc,
    .word "var",.word "actual",.eq,.word "typeof",.word "f",.lp,.rp,.semi] t
  let ⟨.str expected,_⟩::t ← take [.word "var",.word "expect",.eq] t | none
  assertion (← take [.semi] t)
  return .named pick expected

end JsProof.Test262.FunctionLiteralClosure
