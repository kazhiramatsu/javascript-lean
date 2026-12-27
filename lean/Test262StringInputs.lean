import Test262StringScripts

/-! Closed String method arguments. A user conversion method has no
parameters, optional counter mutation, and one final return or throw.
Only a previous mutable declaration can be the target of postfix ++.
Computed keys are limited to the actual well-known symbols. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringScripts.Parser
open Objects
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)

structure Scope where
  values : List String := []
  mutableNames : List String := []
  aliases : List (String × String) := []

def Scope.alias (env : Scope) (name : String) :=
  (env.aliases.find? (fun p => p.1 == name)).map Prod.snd

def Scope.safe (env : Scope) (name : String) :=
  Realm.scriptIdentifier name && !env.values.contains name && (env.alias name).isNone

def Scope.bind (env : Scope) (name : String) (writable : Bool) : Scope :=
  {env with
    values := name :: env.values
    mutableNames := if writable then name :: env.mutableNames else env.mutableNames}

def one : Reader (Option Datum)
  | .rp :: rest => some (none,rest)
  | xs => do
    let (d,.rp :: rest) ← literal xs | none
    return (some d,rest)

def primitive : Reader Atom
  | .word "Symbol" :: .lp :: xs => do
    let (d,rest) ← one xs
    return (.symbol d,rest)
  | xs => do
    let (d,rest) ← literal xs
    return (.datum d,rest)

def simple : Reader Simple
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word "null" :: .rp :: rest =>
    some (.bare true,rest)
  | .lc :: .rc :: rest | .word "new" :: .word "Object" :: .lp :: .rp :: rest
  | .word "Object" :: .lp :: .rp :: rest => some (.bare false,rest)
  | .word "Object" :: .lp :: xs | .word "new" :: .word "Object" :: .lp :: xs => do
    let (x,.rp :: tail) ← primitive xs | none
    return (.boxed x,tail)
  | .word "new" :: .word name :: .lp :: xs => do
    let family ← BoxedMethod.Parser.family name
    let (d,.rp :: tail) ← literal xs | none
    guard (family.accepts d)
    return (.boxed (.datum d),tail)
  | .lb :: .rb :: rest => some (.array none,rest)
  | .lb :: xs => do
    let (d,.rb :: rest) ← literal xs | none
    return (.array (some d),rest)
  | xs => do
    let (v,rest) ← primitive xs
    return (.atom v,rest)

def exit : Reader Exit
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: .rp :: xs => do
    return (.raise,← blockEnd xs)
  | .word "return" :: xs => do
    let (v,tail) ← simple xs
    return (.give v,← blockEnd tail)
  | _ => none

def body (env : Scope) : Reader Body
  | .word name :: .question :: .semi :: xs => do
    guard (env.mutableNames.contains name)
    let (finish,tail) ← exit xs
    return (⟨some name,finish⟩,tail)
  | xs => do
    let (finish,tail) ← exit xs
    return (⟨none,finish⟩,tail)

def member (env : Scope) : Reader Member
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .lc :: xs => do
    let (b,tail) ← body env xs
    return (.method b,tail)
  | .colon :: xs => do
    let (v,tail) ← literal xs
    return (.datum v,tail)
  | _ => none

def fieldKey : Reader Key
  | .word "toString" :: xs => some (Conversion.toStringKey,xs)
  | .word "valueOf" :: xs => some (Conversion.valueOfKey,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs => some (primitiveKey,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb :: xs => some (matchKey,xs)
  | _ => none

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

def argument (env : Scope) : Reader Argument := fun ts => do
  if let some (v,rest) := simple ts then return (.simple v,rest)
  match ts with
  | .word name :: xs =>
    guard (env.values.contains name)
    return (.name name,xs)
  | .lc :: xs =>
    let (entries,rest) ← fields env [] 4 xs
    return (.object entries,rest)
  | _ => none

def params (env : Scope) : Nat → Reader (List Argument)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp :: xs := ts then return ([],xs)
    let (x,tail) ← argument env ts
    match tail with
    | .rp :: xs => return ([x],xs)
    | .comma :: xs =>
      let (rest,last) ← params env n xs
      return (x :: rest,last)
    | _ => none

end JsProof.Test262.StringScripts.Parser
