import Test262RegExpCharacterClassesTerms

/-! Both loop headers, both guards and every name inside the
diagnostic branch must agree with the declarations. The final join
and message concatenation are mandatory. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.RegExpCharacterClasses
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text)

open TypedArrayBrands (Reader Tokens)

def iteration (over : String) : Reader String
  | .word "for"::.lp::.word "const"::.word each::.word "of"::.word name::.rp::.lc::
    .word "if"::.lp::t => do
    guard (name == over)
    return (each,t)
  | _ => none

def condition (positive : Bool) (rx input : String) (ts : Tokens) : Option Tokens := do
  let (bang,start) := match ts with
    | .bang::rest => (true,rest)
    | _ => (false,ts)
  let .word name::.dot::.word "test"::.lp::.word arg::.rp::.rp::.lc::t := start | none
  guard (positive == bang && name == rx && arg == input)
  return t

def appendError (out item : String) : Tokens → Option Tokens
  | .word errors::.dot::.word "push"::.lp::.text [48,120]::.sign false::
    .word ch::.dot::.word "codePointAt"::.lp::.decimal 0::.rp::.dot::.word "toString"::
    .lp::.decimal 16::.rp::.rp::.semi::.rc::.rc::.rc::.rc::t => do
    guard (out == errors && item == ch)
    return t
  | _ => none

def expectation (out : String) : Tokens → Option (Nat × Text)
  | [.word "assert",.dot,.word "sameValue",.lp,.word lhs,.dot,.word "length",
    .comma,.decimal expected,.comma,.text msg,.sign false,.word rhs,.dot,.word "join",
    .lp,.text [44],.rp,.rp,.semi] => do
    guard (lhs == out && rhs == out && expected ≤ 9007199254740991)
    return (expected,msg)
  | _ => none

end JsProof.Test262.RegExpCharacterClasses
