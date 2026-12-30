import Test262StringContextReplaceRun
import Test262StringPatternSyntax

/-! Closed declarations, no reassignment, ASCII subject and a
single unflagged literal. Check every variable occurrence again
in the message's dormant expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringContextReplace
open TypedArrayBrands (Tokens)
open StringPattern.Parser (safe restricted)

abbrev lexAll := RegExpScan.lexAll

def call (src rx repl : String) : Tokens → Option Tokens
  | .word s::.dot::.word "replace"::.lp::.word r::.comma::.word v::.rp::t => do
    guard (s == src && r == rx && v == repl)
    return t
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "var"::.word src::.gt::.text s::.semi::t := ts.map Lex.Token.kind | none
  let .word "var"::.word rx::.gt::.word name::.semi::t := t | none
  let .word "var"::.word repl::.gt::.text template::.semi::.word "if"::.lp::t := t | none
  guard (safe src && safe rx && safe repl && src != rx && src != repl && rx != repl)
  guard (StringPattern.charRange s && s.length ≤ 96 && template.length ≤ 256)
  guard (compile name).isSome
  let .word "!=="::.text expected::.rp::.lc::.word "throw"::.word "new"::t ←
    call src rx repl t | none
  let .word "Test262Error"::.lp::.text _::.sign false::t := t | none
  let [.rp,.semi,.rc] ← call src rx repl t | none
  return ⟨s,name,template,expected⟩

end JsProof.Test262.StringContextReplace
