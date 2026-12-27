import Test262StringCallScripts

/-! The value fragment admits immediate, parameterless functions with
a single literal return or an empty body. No free variable, new target,
argument observation, eval or callable result is available there. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCalls.Parser
open Objects
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open StringScripts (Argument Member)
open StringScripts.Parser (Scope fieldKey)

def undef := Argument.simple (.atom (.datum .undef))
def datum (d : Datum) := Argument.simple (.atom (.datum d))

def member (env : Scope) : Reader Member
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: .rc :: xs =>
    some (.method ⟨none,.give (.atom (.datum .undef))⟩,xs)
  | .colon :: .word "void" :: .decimal 0 :: xs => some (.datum .undef,xs)
  | xs => StringScripts.Parser.member env xs

def fields (env : Scope) (seen : List Key) : Nat → Reader (List (Key × Member))
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (k,xs) ← fieldKey ts
    guard (!seen.contains k)
    let (v,tail) ← member env xs
    match tail with
    | .rc :: more | .comma :: .rc :: more => return ([(k,v)],more)
    | .comma :: more =>
      let (rest,last) ← fields env (k :: seen) n more
      return ((k,v) :: rest,last)
    | _ => none

def argument (env : Scope) : Reader Argument
  | .word "void" :: .decimal 0 :: xs => some (undef,xs)
  | .lc :: .rc :: xs => some (.simple (.bare false),xs)
  | .lc :: xs => do
    let (entries,rest) ← fields env [] 4 xs
    return (.object entries,rest)
  | xs => StringScripts.Parser.argument env xs

def immediate : Reader Input
  | .rc :: .lp :: .rp :: xs => some (.immediate none,xs)
  | .word "return" :: xs => do
    let (d,tail) ← literal xs
    let .lp :: .rp :: rest ← blockEnd tail | none
    return (.immediate (some d),rest)
  | _ => none

def stringArg (env : Scope) (boxed : Bool) : Reader Input
  | .rp :: xs => some (.string boxed (datum (.text [])),xs)
  | xs => do
    let (x,.rp :: rest) ← argument env xs | none
    return (.string boxed x,rest)

def values : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp :: xs := ts then return ([],xs)
    let (v,rest) ← literal ts
    match rest with
    | .rp :: more => return ([v],more)
    | .comma :: more =>
      let (tail,last) ← values n more
      return (v :: tail,last)
    | _ => none

def construct (env : Scope) : Reader Input
  | .word "String" :: .lp :: xs => stringArg env true xs
  | .word "Boolean" :: .lp :: xs => do
    let (d,rest) ← StringScripts.Parser.one xs
    return (.plain (.simple (.boxed (.datum (.flag ((d.getD .undef).truth))))),rest)
  | .word "Boolean" :: .semi :: rest =>
    some (.plain (.simple (.boxed (.datum (.flag false)))),.semi :: rest)
  | .word "Array" :: .lp :: xs => do
    let (items,rest) ← values xs.length xs
    if let [.number _] := items then none
    return (.list items,rest)
  | xs => do
    let (v,tail) ← argument env (.word "new" :: xs)
    return (.plain v,tail)

def shift (id : String) (byCall : Bool) : Reader Input
  | .sign negative :: .decimal n :: xs =>
    some (.length id byCall (if negative then -Int.ofNat n else Int.ofNat n),xs)
  | xs => some (.length id byCall 0,xs)

def input (env : Scope) : Reader Input
  | .word "new" :: xs => construct env xs
  | .word "String" :: .lp :: xs => stringArg env false xs
  | .word "function" :: .lp :: .rp :: .lc :: xs => immediate xs
  | .word "void" :: .decimal 0 :: xs => some (.discarded (.number .posZero),xs)
  | .word name :: .dot :: .word "length" :: xs => do
    guard (env.values.contains name)
    shift name false xs
  | .word name :: .dot :: .word "toString" :: .lp :: .rp :: .dot :: .word "length" :: xs => do
    guard (env.values.contains name)
    shift name true xs
  | .text a :: .equal true true :: .text b :: xs => some (.different (.text a) (.text b),xs)
  | .word "true" :: .sign false :: .decimal n :: xs => some (.increment true n,xs)
  | .word "false" :: .sign false :: .decimal n :: xs => some (.increment false n,xs)
  | xs => do
    let (x,rest) ← argument env xs
    return (.plain x,rest)

def params (env : Scope) : Nat → Reader (List Input)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp :: xs := ts then return ([],xs)
    let (x,tail) ← input env ts
    match tail with
    | .rp :: xs => return ([x],xs)
    | .comma :: xs =>
      let (rest,last) ← params env n xs
      return (x :: rest,last)
    | _ => none

end JsProof.Test262.StringCalls.Parser
