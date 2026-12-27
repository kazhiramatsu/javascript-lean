import Test262StringCastRun

/-! Captured counters must be active before the method is created.
The object grammar uses unique data keys, including the well-known
primitive-conversion symbol. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCast.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open Values (Text Datum)
open BigIntMethod.Parser (blockEnd)

structure Scope where
  bound : List String := []
  counters : List String := []

def Scope.value (env : Scope) (name : String) :=
  env.bound.contains name && !env.counters.contains name

def literal : Reader Datum
  | .decimal n :: xs => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),xs)
  | .text t :: xs => do
    guard (Strings.allowed t)
    return (.text t,xs)
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | .word "null" :: xs => some (.null,xs)
  | _ => none

def atom (env : Scope) : Reader Atom := fun ts => do
  if let some (d,xs) := literal ts then return (.datum d,xs)
  let .word id :: xs := ts | none
  guard (env.value id)
  return (.name id,xs)

def key : Reader Key
  | .word "toString" :: xs => some (Conversion.toStringKey,xs)
  | .word "valueOf" :: xs => some (Conversion.valueOfKey,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs =>
    some (StringScripts.primitiveKey,xs)
  | _ => none

def finish : Reader Exit
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs => do
    return (.error,← blockEnd xs)
  | .word "throw" :: .text t :: xs => do return (.message t,← blockEnd xs)
  | .word "return" :: .word "Symbol" :: .lp :: .rp :: xs => do return (.symbol,← blockEnd xs)
  | .word "return" :: xs => do
    let (d,rest) ← literal xs
    return (.value d,← blockEnd rest)
  | _ => none

def method (env : Scope) : Reader Method
  | .word counter :: .word "+=" :: .decimal 1 :: .semi :: xs
  | .word counter :: .question :: .semi :: xs => do
    guard (env.counters.contains counter)
    let (e,tail) ← finish xs
    return (⟨some counter,e⟩,tail)
  | xs => do
    let (e,tail) ← finish xs
    return (⟨none,e⟩,tail)

def entry (env : Scope) : Reader Entry
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .lc :: xs => do
    let (m,tail) ← method env xs
    return (.method m,tail)
  | .colon :: xs => do
    let (d,tail) ← literal xs
    return (.datum d,tail)
  | _ => none

def fields (env : Scope) (seen : List Key) : Nat → Reader Fields
  | _,.rc :: tail => some ([],tail)
  | n+1,ts => do
    let (k,more) ← key ts
    guard (!seen.contains k)
    let (v,xs) ← entry env more
    match xs with
    | .rc :: tail => return ([(k,v)],tail)
    | .comma :: tail =>
      let (rest,last) ← fields env (k :: seen) n tail
      return ((k,v) :: rest,last)
    | _ => none
  | 0,_ => none

def initializer (env : Scope) : Reader Initializer
  | .lc :: ts => do
    let (members,.semi :: more) ← fields env [] 3 ts | none
    return (.object members,more)
  | ts => do
    let (d,.semi :: more) ← literal ts | none
    return (.datum d,more)

end JsProof.Test262.StringCast.Parser
