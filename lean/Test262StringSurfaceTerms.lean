import Test262StringSurfaceRun

/-! Fixed binding kinds keep counters and loop variables separate from
holder objects. Function.prototype additions must avoid own and inherited
names of the two intrinsic functions that can be observed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringSurface.Parser
open Objects
open StringMutation (Source)
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open StringCreation.Parser (datum text)

inductive Binding where
  | wrapper | saved | loop
  deriving DecidableEq

abbrev Scope := List (String × Binding)

def kind (env : Scope) (n : String) := (env.find? (fun pair => pair.1 == n)).map Prod.snd

def fresh (env : Scope) (n : String) :=
  Realm.scriptIdentifier n && (kind env n).isNone &&
    !["arguments","eval","assert","undefined"].contains n

def receiver (env : Scope) (n : String) : Option Source := do
  if n = "String" then return .string
  guard (kind env n = some .wrapper)
  return .localName n

def extra (name : String) :=
  Realm.scriptIdentifier name &&
    !["name","arguments","caller","call","apply","bind","length","prototype",
      "fromCharCode","fromCodePoint","raw"].contains name

def property (env : Scope) (name : String) (k : Text) : Option (Source × Key) := do
  let r ← receiver env name
  if name = "String" then guard (k = Assignments.ascii "prototype")
  else guard (k = Assignments.ascii "length")
  return (r,.string k)

def bare (name : String) (k : String) : Bool :=
  k == "length" || (name == "String" && extra k)

def item (env : Scope) : Tokens → Option Tokens
  | .text _ :: tail => some tail
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word "isPrototypeOf" ::
      .lp :: .word "String" :: .rp :: tail => some tail
  | .word name :: .dot :: .word fn :: .lp :: .text _ :: .rp :: more => do
    let _ ← receiver env name
    guard (fn = "hasOwnProperty" ∨ fn = "propertyIsEnumerable")
    return more
  | .word name :: .dot :: .word _ :: tail => do
    let _ ← receiver env name
    return tail
  | .word name :: tail => do
    guard ((kind env name).isSome)
    return tail
  | _ => none

def message (env : Scope) : Nat → Tokens → Option Tokens
  | 0,_ => none
  | _+1,.rp :: xs => blockEnd xs
  | n+1,.sign false :: xs => do message env n (← item env xs)
  | _,_ => none

def diagnostic (env : Scope) : Tokens → Option Tokens
  | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: xs => message env (xs.length+1) xs
  | _ => none

def guardTest (env : Scope) : Reader Action
  | .bang :: .lp :: .word "Function" :: .dot :: .word "prototype" :: .dot ::
      .word "isPrototypeOf" :: .lp :: .word "String" :: .rp :: .rp :: tail =>
    some (.test .string .parent,tail)
  | .bang :: .lp :: .word name :: .dot :: .word "hasOwnProperty" :: .lp ::
      .text k :: .rp :: .rp :: tail => do
    let (r,key) ← property env name k
    return (.test r (.inspect key .present),tail)
  | .word name :: .dot :: .word "propertyIsEnumerable" :: .lp :: .text k :: .rp :: tail => do
    let (r,key) ← property env name k
    return (.test r (.inspect key .hidden),tail)
  | .word "String" :: .dot :: .word "prototype" :: .equal true true :: .word saved :: tail => do
    guard (kind env saved = some .saved)
    return (.identity saved,tail)
  | .word name :: .dot :: .word k :: .equal true true :: tail => do
    guard (bare name k)
    let (expected,rest) ← datum tail
    return (.test (← receiver env name) (.compare (PrimitiveHome.key k) false expected),rest)
  | .word name :: .equal false true :: tail => do
    guard (kind env name = some .wrapper)
    let (s,rest) ← text tail
    return (.test (.localName name) (.text s),rest)
  | _ => none

def same (env : Scope) : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
      .dot :: .word k :: .comma :: xs => do
    guard (bare name k)
    let (d,tail) ← datum xs
    return (.test (← receiver env name) (.compare (PrimitiveHome.key k) true d),← close none tail)
  | _ => none

def body : Reader Text
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .text result :: xs => do
    return (result,← blockEnd xs)
  | _ => none

def update (env : Scope) : Reader Action
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word k :: .gt :: xs => do
    guard (extra k)
    let (d,.semi :: tail) ← datum xs | none
    return (.add (PrimitiveHome.key k) d,tail)
  | .word name :: .dot :: .word k :: .gt :: xs => do
    guard (kind env name = some .wrapper ∧ (k = "valueOf" ∨ k = "toString"))
    let (s,.semi :: tail) ← body xs | none
    return (.test (.localName name) (.install (PrimitiveHome.key k) s),tail)
  | _ => none

end JsProof.Test262.StringSurface.Parser
