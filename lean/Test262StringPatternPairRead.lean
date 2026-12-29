import Test262StringPatternPairTerms

/-! Match every assertion, including the entire throw expression
and both indexed reads. Postfix ++ has a restricted line break. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternPair
open TypedArrayBrands (Tokens Reader)
open Parser (Names opening ending)

abbrev lexAll := RegExpScan.lexAll

def lines : Lex.Tokens → Bool
  | [] => true
  | t::ts =>
    (match t.kind with | .question => !t.line | _ => true) && lines ts

def field (i : Option String) (name : String) : Tokens → Option Tokens
  | .dot::.word k::t => if i.isNone && k == name then some t else none
  | .lb::.word k::.rb::t => if i == some k then some t else none
  | _ => none

def message (n : Names) (i : Option String) (method : String) :
    Nat → Tokens → Option Tokens
  | _,.rp::.semi::.rc::t => some t
  | k+1,.sign false::.word j::.sign false::.text _::t => do
    guard (i == some j)
    message n i method k t
  | _+1,.sign false::.word a::t => do
    guard (a == n.matched)
    let .rp::.semi::.rc::t ← field i method t | none
    return t
  | _,_ => none

def branch (n : Names) (i : Option String) (method : String) : Tokens → Option Tokens
  | .word "if"::.lp::.word a::t => do
    guard (a = n.matched)
    let .word "!=="::.word b::t ← field i method t | none
    guard (b = n.expected)
    let .rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t ←
      field i method t | none
    message n i method 8 t
  | _ => none

def each (n : Names) : Reader String
  | .word "for"::.lp::.word "var"::.word i::.gt::.decimal 0::.semi::
      .word test::.logical .coalesce::.word bound::.dot::.word "length"::
      .semi::.word update::.question::.rp::.lc::t => do
    guard (n.fresh i && test == i && bound == n.expected && update == i)
    let .rc::rest ← branch n (some i) "" t | none
    return (i,rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts && lines ts)
  let (n,p,t) ← opening (ts.map Lex.Token.kind)
  let t ← branch n none "length" t
  let t ← branch n none "index" t
  let t ← branch n none "input" t
  let (i,t) ← each n t
  guard (ending n i p t)
  return p

end JsProof.Test262.StringPatternPair
