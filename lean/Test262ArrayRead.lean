import Test262ArrayInputs

/-! Test262 assertions and statements for closed Array scripts.
An expected RangeError must arise from the attempted operation itself.
The deliberately failing branch is parsed as a full expression even
though a successful proof must establish that it is unreachable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.ArrayScripts
open Values
namespace Parser
open Assignments.Parser

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def attempt : Reader Attempt
  | ts => do
    let (b,rest) ← base ts
    match rest with
    | .semi :: tail =>
      let .invoke .. := b | none
      return (.construct b,tail)
    | .dot :: .word "length" :: .gt :: xs =>
      let (v,.semi :: tail) ← atom xs | none
      return (.length b v,tail)
    | _ => none

private def assertion : Reader Statement
  | .word "throws" :: .lp :: .word "RangeError" :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (op,.rc :: tail) ← attempt xs | none
    return (.throws op,← endAssertion tail)
  | .word which :: .lp :: ts => do
    guard (which = "sameValue" ∨ which = "notSameValue")
    let (x,.comma :: xs) ← expr ts | none
    let (y,tail) ← expr xs
    return (.same (which == "notSameValue") x y,← endAssertion tail)
  | _ => none

private def onFailure : Reader Expr
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
      .sign false :: .lp :: xs => do
    let (x,.rp :: .rp :: .semi :: .rc :: tail) ← expr xs | none
    return (x,tail)
  | _ => none

private def reset : Tokens → Option Bool × Tokens
  | .word "var" :: .word "x" :: .gt :: .lb :: .rb :: .semi :: tail => (some true,tail)
  | .word "x" :: .gt :: .lb :: .rb :: .semi :: tail => (some false,tail)
  | ts => (none,ts)

private def catchBody : Reader Bool
  | .word "catch" :: .lp :: .word "e" :: .rp :: .lc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "e" ::
      .word "instanceof" :: .word "RangeError" :: .comma :: .word b :: ts => do
    guard (b = "true" ∨ b = "false")
    let .rc :: tail ← endAssertion ts | none
    return (b == "true",tail)
  | _ => none

private def statement : Reader Statement
  | .word "assert" :: .dot :: xs => assertion xs
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind true id v,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind false id v,tail)
  | .word "try" :: .lc :: ts => do
    let (setup,body) := reset ts
    let (op,rest) ← attempt body
    let (fallback,handler) ← onFailure rest
    let (expected,tail) ← catchBody handler
    return (.caught setup op fallback expected,tail)
  | .word "if" :: .lp :: ts => do
    let (left,.bang :: .gt :: .gt :: rest) ← expr ts | none
    let (right,.rp :: .lc :: body) ← expr rest | none
    let (fallback,tail) ← onFailure body
    return (.requireEqual left right fallback,tail)
  | ts => do
    let (receiver,more) ← base ts
    let (k,.gt :: rhs) ← property more | none
    let (v,.semi :: tail) ← expr rhs | none
    return (.write receiver k v,tail)

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Source.Token.kind)

end JsProof.Test262.ArrayScripts
