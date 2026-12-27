import Test262StringPrimitiveCallRun
import Test262StringLiteralScan

/-! One argument per comparison. Arrays contain only literal values,
with no holes or interleaved evaluations. Number and its NaN property
cannot be replaced by this declaration-free fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringPrimitiveCall
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open StringCalls (Chain Method Input Statement)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal)
open StringCalls.Parser (datum)

def elements : Nat → Reader (List Values.Datum)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rb :: xs := ts then return ([],xs)
    let (d,rest) ← literal ts
    match rest with
    | .rb :: xs => return ([d],xs)
    | .comma :: xs =>
      let (ds,tail) ← elements n xs
      return (d :: ds,tail)
    | _ => none

def input : Reader Input
  | .word "Number" :: .dot :: .word "NaN" :: tail => do
    let (.normal (.primitive v),_) ← constant | none
    return (.plain (datum v),tail)
  | .lb :: tail => do
    let (ds,rest) ← elements (tail.length+1) tail
    return (array ds,rest)
  | .lc :: .rc :: tail => some (.plain (.simple (.bare false)),tail)
  | ts => do
    let (d,tail) ← literal ts
    return (.plain (datum d),tail)

def call : Reader Chain
  | .text s :: .dot :: .word name :: .lp :: xs => do
    let m ← Method.resolve name
    let (x,.rp :: tail) ← input xs | none
    return (⟨.plain (datum (.text s)),⟨m,[x]⟩,[]⟩,tail)
  | _ => none

def message : Tokens → Option Tokens
  | .text _ :: .rp :: xs => blockEnd xs
  | .text _ :: .sign false :: .lp :: xs => do
    let (_,.rp :: .rp :: tail) ← call xs | none
    blockEnd tail
  | .text _ :: .sign false :: xs => do
    let (_,.rp :: tail) ← call xs | none
    blockEnd tail
  | _ => none

def statement : Reader Statement
  | .word "if" :: .lp :: xs => do
    let (c,.equal true true :: tail) ← call xs | none
    let (d,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: msg) ← literal tail | none
    return (.observe ⟨false,c,[],.strict d⟩,← message msg)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (c,.comma :: tail) ← call xs | none
    let (d,last) ← literal tail
    return (.observe ⟨false,c,[],.same d⟩,← close none last)
  | _ => none

def rest : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (q,tail) ← statement xs
    return q :: (← rest n tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (q,tail) ← Parser.statement (ts.map Lex.Token.kind)
  return q :: (← Parser.rest tail.length tail)

end JsProof.Test262.StringPrimitiveCall
