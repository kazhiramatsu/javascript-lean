import Test262SuppressionOrder

/-! Use each literal in the index comparisons, including the notSameValue assertion on the first index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression.Parse
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take)
open ProxyCall.Read (assertionEnd)
open ResourceInspect.Parse (same)

def nameIndex (x : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (s,t) ← strLit (← take [.word "const",.word x,.eq,.word "keys",.dot,
    .word "indexOf",.lp] ts)
  return (s,← take [.rp,.semi] t)

def following (x prior : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (s,t) ← nameIndex x ts
  let t ← take (same ++ [.word x,.comma,.word prior,.plus,.number 1]) t
  return (s,← assertionEnd t)

def order (ts : Tokens) : Option Order := do
  let flag := Lexeme.word "messageStringified"
  let t ← take [.word "let",flag,.eq,.word "false",.semi,
    .word "const",.word "message",.eq,.lc,.word "toString",.lp,.rp,.lc,
    flag,.eq,.word "true",.semi,.word "return"] ts
  let ⟨.str s,false⟩::t := t | none
  let t ← take [.semi,.rc,.rc,.semi,
    .word "const",.word "error",.eq,.lc,.rc,.semi,
    .word "const",.word "suppressed",.eq,.lc,.rc,.semi,
    .word "const",.word "e",.eq] t
  let (b,t) ← bool (← take (initHead ++ [.word "error",.comma,.word "suppressed",
    .comma,.word "message",.rp,.semi] ++ same ++ [flag,.comma]) t)
  let t ← take [.word "const",.word "keys",.eq,.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word "e",.rp,.semi] (← assertionEnd t)
  let (a,t) ← nameIndex "messageIndex" t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "messageIndex",
    .comma,.minus,.number 1] t
  let (x,t) ← following "errorIndex" "messageIndex" (← assertionEnd t)
  let (y,t) ← following "suppressedIndex" "errorIndex" t
  finish t
  return ⟨s,b,a,x,y⟩

end JsProof.Test262.Suppression.Parse
