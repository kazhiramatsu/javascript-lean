import Test262StringTrimBoxRun
import Test262StringTrimTerms

/-! Closed String calls and construction with zero or one primitive
literal. Result and receiver observations may use different strings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringTrimBox
open TypedArrayBrands (Reader Tokens)
open StringTrim.Parser
abbrev lexAll := StringCreationScan.lexAll

def operand : Reader StringCreation.Invocation := fun ts => do
  let (a,xs) ← StringCreation.Parser.invocation ts
  match a.input with
  | .missing | .value _ => return (a,xs)
  | _ => none

def body : Tokens → Option Program
  | .word "var" :: .word n :: .gt :: xs => do
    guard (legal n)
    let (a,.semi :: ys) ← operand xs | none
    let (s,tail) ← member n "trim" ys
    if tail.isEmpty then return ⟨a,false,s,none⟩
    let (u,[]) ← member n "toString" tail | none
    return ⟨a,false,s,some u⟩
  | ts => do
    let (a,.rp :: ys) ← operand (← explicit (← beginSame ts)) | none
    let (s,[]) ← expected ys | none
    return ⟨a,true,s,none⟩

def parse (ts : Lex.Tokens) := body (ts.map Lex.Token.kind)

end JsProof.Test262.StringTrimBox
