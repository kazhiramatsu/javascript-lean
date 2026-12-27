import Test262ArraySearchInputs

/-! A complete statement parse is required. Assertions can only catch
TypeErrors produced by the search itself. Failed argument evaluation
or unrecognized dispatch has no semantics in this closed profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.SearchScripts
namespace Parser

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .word "throws" :: .lp :: .word "TypeError" :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.search c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws c,← endAssertion tail)
  | .word which :: .lp :: ts => do
    guard (which = "sameValue" ∨ which = "notSameValue")
    let (x,.comma :: xs) ← expr ts | none
    let (y,tail) ← expr xs
    return (.same (which == "notSameValue") x y,← endAssertion tail)
  | _ => none

def storage : Term → Bool
  | .name _ | .builtin _ => true
  | _ => false

def statement : Reader Statement
  | .word "assert" :: .dot :: xs => assertion xs
  | .word "var" :: .word id :: .semi :: xs => do
    guard (localName id)
    return (.uninitialized id,xs)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind true id v,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind false id v,tail)
  | ts => do
    let (base,xs) ← term ts
    guard (storage base)
    let (k,.gt :: rhs) ← property xs | none
    let (v,.semi :: tail) ← expr rhs | none
    return (.write base k v,tail)

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.SearchScripts
