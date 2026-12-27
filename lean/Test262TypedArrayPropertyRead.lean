import Test262TypedArrayPropertySyntax

/-! Only literal descriptor fields and pure references are admitted.
Field order is immaterial. Repeated keys, unrelated effects and any
statement after the destructive configurability probe are declined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayProperties
open TypedArrayBrands

namespace Parser

def operand : Reader Operand
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: xs =>
    some (.arrayToString,xs)
  | .word "typeof" :: rest => do
    let (r,tail) ← TypedArrayBrands.Parser.reference rest
    return (.typeOf r,tail)
  | xs => do
    if let some (v,rest) := SearchScripts.Parser.scalar xs then return (.literal v,rest)
    let (r,rest) ← TypedArrayBrands.Parser.reference xs
    match rest with
    | .dot :: .word "name" :: tail => return (.metadata r "name",tail)
    | .dot :: .word "length" :: tail => return (.metadata r "length",tail)
    | _ => return (.read r,rest)

def setup : Reader Setup
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => do
    let (actual,.comma :: xs) ← operand rest | none
    let (expected,tail) ← operand xs
    return (.same actual expected,← AccessorScripts.Parser.endAssertion tail)
  | xs => do
    let (.bind name initial,rest) ← TypedArrayBrands.Parser.statement xs | none
    match initial with
    | .descriptor .. | .ref _ => return (.bind name initial,rest)
    | _ => none

def address : Reader Address
  | .lp :: rest => do
    let (r,.comma :: xs) ← TypedArrayBrands.Parser.reference rest | none
    let (name,tail) ← TypedArrayBrands.Parser.key xs
    return (⟨r,name⟩,tail)
  | _ => none

private structure Fields where
  value : Option Operand := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

private def field : Reader String
  | .word name :: .colon :: xs => some (name,xs)
  | xs => do
    let (.named name,.colon :: rest) ← TypedArrayBrands.Parser.key xs | none
    return (name,rest)

private def boolean : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

private def update (f : Fields) (xs : Tokens) : Option (Fields × Tokens) := do
  let (name,rest) ← field xs
  match name with
  | "value" =>
    guard f.value.isNone
    let (v,tail) ← operand rest
    return ({f with value := some v},tail)
  | "writable" =>
    guard f.writable.isNone
    let (v,tail) ← boolean rest
    return ({f with writable := some v},tail)
  | "enumerable" =>
    guard f.enumerable.isNone
    let (v,tail) ← boolean rest
    return ({f with enumerable := some v},tail)
  | "configurable" =>
    guard f.configurable.isNone
    let (v,tail) ← boolean rest
    return ({f with configurable := some v},tail)
  | _ => none

private def finish (f : Fields) (ts : Tokens) : Option Claims := do
  match ts with
  | [.rp] | [.rp,.semi] => return ⟨f.value,← f.writable,← f.enumerable,← f.configurable⟩
  | _ => none

private def fields : Nat → Fields → Tokens → Option Claims
  | 0,_,_ => none
  | n+1,f,ts => do
    let (next,tail) ← update f ts
    match tail with
    | .rc :: rest | .comma :: .rc :: rest => finish next rest
    | .comma :: rest => fields n next rest
    | _ => none

def request : Tokens → Option Request
  | .word "verifyProperty" :: rest => do
    let (first,.comma :: .lc :: tail) ← address rest | none
    return .data first (← fields 4 {} tail)
  | .word "verifyNotEnumerable" :: rest => do
    let (first,.rp :: .semi :: .word "verifyConfigurable" :: tail) ← address rest | none
    let (last,ts) ← address tail
    match ts with
    | [.rp] | [.rp,.semi] => return .accessors first last
    | _ => none
  | _ => none

def program : Nat → List Setup → Tokens → Option Program
  | 0,_,_ => none
  | n+1,rev,ts => do
    if let some final := request ts then return ⟨rev.reverse,final⟩
    let (s,rest) ← setup ts
    program n (s :: rev) rest

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let tokens := ts.map Lex.Token.kind
  guard (tokens.any fun k => match k with | .word "TypedArray" => true | _ => false)
  Parser.program tokens.length [] tokens

end JsProof.Test262.TypedArrayProperties
