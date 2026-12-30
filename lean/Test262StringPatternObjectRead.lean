import Test262StringPatternObjectSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.StringPatternObject
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted primitive)
open Parser (Scope projection invocation)

abbrev lexAll := RegExpScan.lexAll

def message (n : Scope) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::.lp::t => do
    let (_,.rp::.rp::.semi::.rc::t) ← projection n t | none
    return t
  | .sign false::t => do
    let (_,.rp::.semi::.rc::t) ← projection n t | none
    return t
  | _ => none

def assertion (n : Scope) : Reader Row
  | .word "if"::.lp::t => do
    let ((m,p),.word "!=="::t) ← projection n t | none
    let (d,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t) ←
      primitive t | none
    return (⟨m,p,d⟩,← message n t)
  | _ => none

def comparisons (n : Scope) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | _,[.word "var",.word id,.semi] => if n.fresh id then some [] else none
  | k+1,t => do
    let (r,t) ← assertion n t
    return r::(← comparisons n k t)
  | _,_ => none

def caught (n : Scope) (t : Tokens) : Option Row := do
  let .word "try"::.lc::.word "var"::.word x::.gt::ts := t | none
  guard (n.fresh x)
  let (m,.semi::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.rp::.semi::
     .rc::.word "catch"::.lp::.word e::.rp::.lc::.word "if"::.lp::.word y::.word "!=="::ts) ←
    invocation n ts | none
  guard (n.fresh e && x != e && e == y)
  let (d,[.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp,.text _,.sign false,
      .word z,.rp,.semi,.rc,.rc]) ← primitive ts | none
  guard (e == z)
  return ⟨m,.caught,d⟩

def rows (n : Scope) : Tokens → Option (List Row)
  | .word "try"::t => do return [← caught n (.word "try"::t)]
  | t => comparisons n 20 t

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts && Parser.afterObject ts)
  let .word "var"::.word obj::.gt::t := ts.map Lex.Token.kind | none
  guard (safe obj)
  let (a,t) ← Parser.binding t
  let ((n,boxed),t) ← Parser.subject obj t
  let xs ← rows n t
  guard (!xs.isEmpty)
  return ⟨a,n.text,boxed,xs⟩

end JsProof.Test262.StringPatternObject
