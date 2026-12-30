import Test262StringFunctionSpanRun

/-! Only empty declarations and a zero-argument Function call are
accepted. An omitted return semicolon is accepted only immediately
before the closing brace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringFunctionSpan
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe)
open Values (Text)

def endBody : Tokens → Option Tokens
  | .semi::.rc::.semi::t | .rc::.semi::t => some t
  | _ => none

def opening : Reader (String × Text)
  | .word id::.dot::.word "valueOf"::.gt::.word "function"::.lp::.rp::.lc::
    .word "return"::.text v::t => do
    guard (safe id && id != "Function")
    return ((id,v),← endBody t)
  | _ => none

def borrow (id : String) : Reader Bool
  | .word "Function"::.dot::.word "prototype"::.dot::.word "substring"::.gt::
    .word "String"::.dot::.word "prototype"::.dot::.word "substring"::.semi::t =>
    some (false,t)
  | .word lhs::.dot::.word "toString"::.gt::.word "function"::.lp::.rp::.lc::.word "return"::
      .word result::t => do
    guard (id == lhs && id == result)
    let .word "Function"::.dot::.word "prototype"::.dot::.word "slice"::.gt::
      .word "String"::.dot::.word "prototype"::.dot::.word "slice"::.semi::u ← endBody t | none
    return (true,u)
  | _ => none

def invocation (id : String) : Bool → Reader Route
  | false,.word r::.dot::.word "substring"::.lp::.word "null"::.comma::
    .word "Function"::.lp::.rp::.rp::t => do
    guard (id == r)
    return (.substring,t)
  | true,.word r::.dot::.word "slice"::.lp::.word "null"::.comma::
    .word "Function"::.lp::.rp::.dot::.word "slice"::.lp::.word first::.comma::
    .decimal n::.rp::.dot::.word "length"::.rp::t => do
    guard (id == r && id == first && n ≤ 8)
    return (.slice n,t)
  | _,_ => none

end JsProof.Test262.StringFunctionSpan
