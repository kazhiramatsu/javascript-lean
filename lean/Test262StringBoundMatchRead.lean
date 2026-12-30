import Test262StringBoundMatchRun

/-! Match a complete try block and guarded comparison, including
the repeated diagnostic expression. Direct eval must yield a plain
alphabetic pattern and cannot affect bindings or call user code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringBoundMatch
open TypedArrayBrands (Tokens Reader)
open StringBoundGlobal (Method localName permit)
open Values (Text)
abbrev lexAll := RegExpScan.lexAll

def opening (m : Method) : Reader String
  | .word "var"::.word id::.gt::.word "String"::.dot::.word "prototype"::.dot::
    .word k::.dot::.word "bind"::.lp::.word "this"::.rp::.semi::t => do
    guard (localName id && k == m.name)
    return (id,t)
  | _ => none

def owner : Tokens → Option Tokens
  | .word "Object"::.dot::.word "prototype"::.dot::.word "toString"::t => some t
  | _ => none

def endTry : Tokens → Option Tokens
  | .semi::.rc::.word "catch"::.lp::.word name::.rp::.lc::.semi::.rc::t
  | .semi::.rc::.word "catch"::.lp::.word name::.rp::.lc::.rc::t =>
    if localName name then some t else none
  | _ => none

def pattern (id : String) : Reader Text
  | .word v::.lp::.word "eval"::.lp::.text s::.rp::.rp::.lb::.decimal 0::.rb::t => do
    guard (id == v && permit s)
    let body ← LiteralEval.single s
    guard (!body.isEmpty && body.all (fun c => decide (65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122)))
    return (s,t)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let (id,.word "try"::.lc::.word "this"::.dot::.word "toString"::.gt::t) ←
    opening .matching (ts.map Lex.Token.kind) | none
  let .word "if"::.lp::.lp::.word "this"::.dot::.word "toString"::.equal true false::t ←
    endTry (← owner t) | none
  let .rp::.logical .andOp::.lp::t ← owner t | none
  let (body,.word "!=="::.text want::.rp::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.sign false::t) ← pattern id t | none
  let (again,[.rp,.semi,.rc]) ← pattern id t | none
  guard (decide (body = again))
  return ⟨id,body,want⟩

end JsProof.Test262.StringBoundMatch
