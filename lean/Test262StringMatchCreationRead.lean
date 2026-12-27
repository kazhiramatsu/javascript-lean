import Test262StringMatchCreationInput

/-! Preserve all result, count and captured-argument assertions.
An omitted matchAll argument follows the undefined branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMatchCreation
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Objects.Strings.MatchCreation (Input)

def total (name : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual :: .comma ::
      .decimal n :: xs => do
    guard (actual = name ∧ n ≤ 9007199254740991)
    return (n,← close none xs)
  | _ => none

def params : Reader Input
  | .rp :: rest => some (.undef,rest)
  | ts => do
    let (arg,.rp :: rest) ← pattern ts | none
    return (arg,rest)

def action (ctx : Context) (ts : Tokens) : Option (Action × Tokens) := do
  match ctx.names with
  | .output ret =>
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text s :: .dot ::
      .word "matchAll" :: .lp :: xs := ts | none
    let (arg,.comma :: .word name :: more) ← params xs | none
    guard (name = ret)
    let (n,tail) ← total ctx.counter (← close none more)
    return (⟨arg,some s,n⟩,tail)
  | .argument recv obs source =>
    let .word "String" :: .dot :: .word "prototype" :: .dot :: .word "matchAll" ::
      .dot :: .word "call" :: .lp :: .word this :: .comma :: xs := ts | none
    guard (this = recv)
    let (arg,.rp :: .semi :: rest) ← pattern xs | none
    let (n,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .comma ::
      .word b :: tail) ← total ctx.counter rest | none
    guard (a = obs ∧ b = source)
    return (⟨arg,none,n⟩,← close none tail)

def actions (ctx : Context) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,rest) ← action ctx ts
    return a :: (← actions ctx n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map (·.kind)
  let (ctx,rest) ← Parser.returning xs <|> Parser.capturing xs
  let a :: tail ← Parser.actions ctx ts.length rest | none
  return ⟨ctx.mode,a :: tail⟩

end JsProof.Test262.StringMatchCreation
