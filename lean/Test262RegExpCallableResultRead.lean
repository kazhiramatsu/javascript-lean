import Test262RegExpCallableResultRun
import Test262RegExpArrowScan

/-! The method body must return a fresh anonymous function. No
line terminator is allowed between return and function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCallableResult
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpIterator (functionPrototype globalId callId symbolId)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
abbrev lexAll := RegExpArrowScan.lexAll

def declareObject : Reader String
  | .word "var" :: .word name :: .gt :: .lc :: .word "exec" :: .lp :: .rp :: .lc ::
    .word "return" :: .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi ::
    .rc :: .rc :: .semi :: ts => do
    guard (RegExpStrictReset.safe [] name)
    return (name,ts)
  | _ => none

def assertion (name : String) : Tokens → Option Program
  | [.word "assert",.dot,.word "sameValue",.lp,.word "RegExp",.dot,.word "prototype",.dot,
     .word "test",.dot,.word "call",.lp,.word obj,.comma,.text s,.rp,.comma,
     .word b,.rp,.semi] => do
    guard (obj = name ∧ (b = "true" ∨ b = "false"))
    return ⟨s,b == "true"⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (name,tail) ← declareObject (ts.map Lex.Token.kind)
  assertion name tail

end JsProof.Test262.RegExpCallableResult
