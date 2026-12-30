import Test262StringPatternCallbackRun
import Test262StringPatternTemplateRead

/-! A single function declaration after the assertion is hoisted
before the argument and receiver initialization. The body contains
two indexed reads, no formal parameters and no shadowing binders. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternCallback
open TypedArrayBrands (Reader Tokens)
open StringPattern.Parser (safe restricted)
open StringPatternTemplate (Names declarations left)

abbrev lexAll := RegExpScan.lexAll

def call (n : Names) : Reader String := fun ts => do
  let .word name::.rp::t ← left n ts | none
  guard (safe name && n.saved != some name && n.regexp != name)
  return (name,t)

def failure (n : Names) (id : String) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::t => do
    let (name,.rp::.semi::.rc::t) ← call n t | none
    guard (id == name)
    return t
  | _ => none

def declaration (id : String) : Tokens → Option Declaration
  | [.word "function",.word name,.lp,.rp,.lc,.word "return",
      .word "arguments",.lb,.decimal i,.rb,.sign false,
      .word "arguments",.lb,.decimal j,.rb,.semi,.rc] => do
    guard (id == name && i ≤ 64 && j ≤ 64)
    return ⟨name,⟨i,j⟩⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let ((n,pat),.word "if"::.lp::t) ← declarations (ts.map Lex.Token.kind) | none
  let (name,.word "!=="::.text s::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::t) ← call n t | none
  let d ← declaration name (← failure n name t)
  return ⟨d,n.value,pat,s⟩

end JsProof.Test262.StringPatternCallback
