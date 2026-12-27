import Test262TypedArrayUpdateDetachRead

/-! The conversion object either supplies the right operand of a
Reflect.set invocation or the value field of a pure descriptor.
The mutable marker, when present, is assigned between the host call
and return. The final assertion refers to that same binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayUpdateDetach.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open TypedArrayDetach.Parser (declaration distinct)
open TypedArrayIndex.Parser (key literal detach finish assertion)
open TypedArrayUpdate.Parser (boolean)
open AccessorScripts.Parser (endAssertion)

def marker : Tokens → Option (Option String × Tokens)
  | .word kind :: .word name :: .gt :: .word "false" :: .semi :: xs =>
    if kind == "let" || kind == "var" then some (some name,xs) else none
  | ts => some (none,ts)

def change : Option String → Tokens → Option Tokens
  | none,xs => some xs
  | some name,.word left :: .gt :: .word "true" :: .semi :: rest =>
    if left == name then some rest else none
  | _,_ => none

def coercion (sample : String) (flag : Option String) : Reader Values.Datum
  | .lc :: .word "valueOf" :: .lp :: .rp :: .lc :: xs => do
    let (true,xs) ← detach sample xs | none
    let .word "return" :: xs ← change flag xs | none
    let (v,.semi :: .rc :: .rc :: tail) ← literal xs | none
    return (v,tail)
  | _ => none

def same (name : String) : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual :: .comma :: xs => do
    guard (actual == name)
    let (b,tail) ← boolean xs
    return (b,← endAssertion tail)
  | _ => none

def store (sample result : String) (flag : Option String) : Reader Trigger
  | .word "Reflect" :: .dot :: .word "set" :: .lp :: .word base :: .comma :: xs => do
    guard (base == sample)
    let (k,.comma :: xs) ← key xs | none
    let (v,.rp :: .semi :: xs) ← coercion sample flag xs | none
    let (expected,rest) ← same result xs
    return (.conversion false k v flag.isSome expected,rest)
  | _ => none

def property (sample desc : String) (flag : Option String) : Reader Trigger
  | .lc :: .word "value" :: .colon :: xs => do
    let (v,.rc :: .semi :: xs) ← coercion sample flag xs | none
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Reflect" ::
      .dot :: .word "defineProperty" :: .lp :: .word base :: .comma :: xs := xs | none
    let (k,.comma :: .word fields :: .rp :: .comma :: xs) ← key xs | none
    guard (base == sample && fields == desc)
    let (expected,rest) ← boolean xs
    return (.conversion true k v flag.isSome expected,← endAssertion rest)
  | _ => none

def observeFlag (flag : Option String) (xs : Tokens) : Option (Option Bool × Tokens) := do
  let some name := flag | return (none,xs)
  let (expected,rest) ← same name xs
  return (some expected,rest)

def conversion (ctx : Context) (xs : Tokens) : Option Program := do
  guard (ctx.literal.isNone && ctx.scope.poison.isNone)
  let sample := ctx.scope.sample
  let (flag,xs) ← marker xs
  let (name,xs) ← declaration xs
  guard (distinct (name :: (flag.toList ++ ctx.scope.names)))
  let (trigger,xs) ← (store sample name flag xs <|> property sample name flag xs)
  let (q,xs) ← assertion sample [] xs
  let (expect,.rc :: tail) ← observeFlag flag xs | none
  guard (finish false tail)
  return ⟨ctx.family,ctx.cells,trigger,[.query q],expect⟩

end JsProof.Test262.TypedArrayUpdateDetach.Parser
