import Test262BigIntMethodRun

/-! This source environment admits one captured method and one
closed receiver binding. A throw-only conversion object is a negative
brand probe. None of those hooks is read by ThisBigIntValue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntMethod.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open BigIntWidth.Parser (primitiveValue)
open BigIntConversion.Parser (big)

structure Scope where
  method : Option (String × Method) := none
  bound : Option (String × Receiver) := none

def Scope.fresh (s : Scope) (x : String) :=
  s.method.map Prod.fst != some x && s.bound.map Prod.fst != some x

def method : String → Option Method
  | "toString" => some .toString
  | "valueOf" => some .valueOf
  | _ => none

def captured (env : Scope) (name : String) : Option Method := do
  let (binding,k) ← env.method
  guard (name = binding)
  return k

def owner : Reader Method
  | .word "BigInt" :: .dot :: .word "prototype" :: .dot :: .word key :: xs =>
    do return (← method key,xs)
  | _ => none

def throwing : Tokens → Option Tokens
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: .word "throw" ::
    .word "new" :: .word "Test262Error" :: .lp :: .text _ :: .rp :: xs =>
    match xs with
    | .semi :: .rc :: tail | .rc :: tail => some tail
    | _ => none
  | _ => none

def hooks : Nat → List Nat → Tokens → Option Tokens
  | _,_,.rc :: xs => some xs
  | 0,_,_ => none
  | n+1,names,xs => do
    let (k,xs) ← DataViewBytes.Parser.hook xs
    let idx := BigIntWidth.Parser.slot k
    guard (!names.contains idx)
    let tail ← throwing xs
    match tail with
    | .rc :: rest => return rest
    | .comma :: rest => hooks n (idx :: names) rest
    | _ => none

def subject (env : Scope) : Reader Receiver
  | .word "Object" :: .lp :: xs => do
    let (v,.rp :: tail) ← primitiveValue xs | none
    return (.boxed .current v,tail)
  | .word "BigInt" :: .lp :: xs => do
    let (v,.rp :: tail) ← primitiveValue xs | none
    return (.computed none v,tail)
  | .word "BigInt" :: .dot :: .word "prototype" :: xs => some (.prototype,xs)
  | .lc :: .word name :: .colon :: .bigint _ :: .rc :: tail => do
    guard (identifier name)
    return (.ordinary,tail)
  | .lc :: xs => do return (.ordinary,← hooks 3 [] xs)
  | .lb :: .bigint _ :: .rb :: tail => some (.ordinary,tail)
  | xs => do
    if let .word name :: tail := xs then
      if let some (localId,x) := env.bound then
        if name == localId then return (x,tail)
    let (v,rest) ← primitiveValue xs
    return (.direct v,rest)

def declaration (env : Scope) : Reader Scope
  | .word "var" :: .word idn :: .gt :: xs => do
    guard (env.fresh idn)
    if let some (method,.semi :: rest) := owner xs then
      -- var creates a fresh own binding for either inherited method
      -- name before its first read in a fresh extensible Script realm.
      guard (env.method.isNone && (Realm.scriptIdentifier idn || idn == method.key))
      return ({env with method := some (idn,method)},rest)
    guard (env.bound.isNone && Realm.scriptIdentifier idn)
    let (value,.semi :: rest) ← subject env xs | none
    if let .computed _ _ := value then none
    return ({env with bound := some (idn,value)},rest)
  | _ => none

end JsProof.Test262.BigIntMethod.Parser
