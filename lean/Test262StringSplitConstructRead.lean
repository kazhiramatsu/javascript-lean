import Test262StringSplitConstructRun

/-! Bind the captured parameter, prototype assignment, constructor
reference and lexical reference. Check all expected array elements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitConstruct
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text)

open StringPattern.Parser (primitive)
abbrev lexAll := RegExpScan.lexAll

def argument : Reader StringSplitProbe.Expr
  | .word "void"::t => do
    let (d,u) ← primitive t
    return (.discard d,u)
  | t => do
    let (d,u) ← primitive t
    return (.literal d,u)

def source : Tokens → Option (String × String × Text × Tokens)
  | .word "function"::.word name::.lp::.word arg::.rp::.lc::.word "this"::.dot::
    .word "toString"::.gt::.word "function"::.lp::.rp::.lc::.word "return"::.word id::
    .sign false::.text suffix::.semi::.rc::.semi::.word "this"::.dot::.word "valueOf"::
    .gt::.word "function"::.lp::.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::
    .lp::.rp::.semi::.rc::.semi::.rc::t => do
    guard (safe name && safe arg && arg != name && arg == id)
    return (name,arg,suffix,t)
  | _ => none

def expected : Nat → Reader (List Text)
  | _,.rb::t => some ([],t)
  | _,.text s::.rb::t => some ([s],t)
  | n+1,.text s::.comma::t => do
    let (xs,u) ← expected n t
    return (s::xs,u)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let (name,param,suffix,.word owner::.dot::.word "prototype"::.dot::.word "split"::
    .gt::.word "String"::.dot::.word "prototype"::.dot::.word "split"::.semi::
    .word "let"::.word id::.gt::.word "new"::.word ctorName::.lp::t) ←
    source (ts.map Lex.Token.kind) | none
  guard (name == owner && name == ctorName && safe id && id != name && id != param)
  let (arg,.rp::.semi::.word "assert"::.dot::.word "compareArray"::.lp::.word receiver::
    .dot::.word "split"::.lp::.text sep::.rp::.comma::.lb::t) ← argument t | none
  guard (id = receiver)
  let (xs,[.rp,.semi]) ← expected t.length t | none
  return ⟨name,id,arg,suffix,sep,xs⟩

end JsProof.Test262.StringSplitConstruct
