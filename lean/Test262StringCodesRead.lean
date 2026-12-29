import Test262StringCodesRun
import Test262RegExpScan
import Test262StringCallInputs

/-! Closed static calls and nested conversion hooks. Names are absent
unless explicitly supplied by the enclosing scope. A legacy conditional
checks the string directly. Its failure arm is parsed in full and cannot
run on an accepted execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000

namespace JsProof.Test262.StringCodes
open TypedArrayBrands (Reader Tokens)
open StringCalls (Input)
open StringScripts.Parser (Scope)

abbrev lexAll := RegExpScan.lexAll

def restricted : Lex.Tokens → Bool
  | [] => true
  | a::ts =>
    let stop := match a.kind with
      | .word "throw" | .word "return" => true
      | _ => false
    !(stop && ts.head?.any (fun x => x.line)) && restricted ts

def method : String → Option Method
  | "fromCharCode" => some .units
  | "fromCodePoint" => some .points
  | _ => none

def argument (env : Scope) : Reader Input
  | .word "new"::.word "String"::.lp::ts => do
    let (d,.rp::ts) ← BoxedMethod.Parser.literal ts | none
    return (.string true (StringCalls.Parser.datum d),ts)
  | ts => do
    let (v,tail) ← StringCalls.Parser.argument env ts
    return (.plain v,tail)

def params (env : Scope) : Nat → Reader (List Input)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp::rest := ts then return ([],rest)
    let (x,t) ← argument env ts
    match t with
    | .rp::tail => return ([x],tail)
    | .comma::tail =>
      let (xs,rest) ← params env n tail
      return (x :: xs,rest)
    | _ => none

def invocation (env : Scope) : Reader Call
  | .word "String"::.dot::.word id::.lp::ts => do
    let m ← method id
    let (xs,t) ← params env 32 ts
    return (⟨m,xs⟩,t)
  | _ => none

def endAssert : Tokens → Option Tokens
  | .rp::.semi::rest
  | .comma::.text _::.rp::.semi::rest => some rest
  | _ => none

def exception : String → Option Expected
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .error
  | _ => none

def statement : Reader (Call × Expected)
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let (c,.comma::.text s::t) ← invocation {} t | none
    return ((c,.text s),← endAssert t)
  | .word "assert"::.dot::.word "throws"::.lp::.word id::.comma::
      .word "function"::.lp::.rp::.lc::t => do
    let want ← exception id
    let (c,.semi::.rc::t) ← invocation {} t | none
    return ((c,want),← endAssert t)
  | .word "if"::.lp::t => do
    let (c,.word "!=="::.text s::.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::
      .lp::.text _::.sign false::t) ← invocation {} t | none
    let (_,.rp::.semi::.rc::rest) ← invocation {} t | none
    return ((c,.text s),rest)
  | _ => none

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (row,tail) ← statement t
    return row :: (← program n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts && !ts.isEmpty)
  program 24 (ts.map Lex.Token.kind)

end JsProof.Test262.StringCodes
