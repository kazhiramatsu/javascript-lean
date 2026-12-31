import Test262FunctionMembershipTokens

/-! Every expectation is parsed as a boolean or the precise error constructor. Preserve the arrow and return line constraints. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def symPath : List Lexeme := [.word "Symbol",.dot,.word "hasInstance"]
def computed := [.lb] ++ symPath ++ [.rb]
def intrinsic := [.word "Function",.dot,.word "prototype"] ++ computed
def builtinCall := intrinsic ++ [.dot,.word "call",.lp]
def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def result (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← truth (← take [.comma] ts)
  return (b,← finish (← take [.rp] t))

def compare (vs : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  result (← take vs (← take same ts))

def returning (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← truth (← tight (← take [.word "return"] ts))
  return (b,← take [.semi,.rc] t)

def throwsBlock (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (valid,t) ← if let some t := take [.word "TypeError"] t then pure (true,t)
      else do pure (false,← take [.word "SyntaxError"] t)
  let t ← tight (← take [.comma,.lp,.rp] t)
  return (valid,← take [.arrow,.lc] t)

def methodBody (ts : Tokens) :=
  take (computed ++ [.lp,.word "v",.rp,.lc]) ts >>= returning

end JsProof.Test262.FunctionMembership
