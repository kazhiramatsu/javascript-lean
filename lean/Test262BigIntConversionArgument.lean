import Test262BigIntConversionRun
import Test262BigIntScan
import Test262GlobalNames

/-! Direct literals, safe-integer offsets and closed primitive hooks.
Any decimal argument passes through the Number conversion once before
BigInt(value). A string literal retains its exact sequence of units. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntConversion

abbrev lexAll := BigIntScan.lexAll

namespace Parser
open Values

abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

structure Scope where
  text : Option String := none
  first : Option String := none
  count : Option String := none
  obj : Option (String × Methods) := none

def Scope.safe (env : Scope) (x : String) : Bool :=
  Realm.scriptIdentifier x && env.text != some x && env.first != some x &&
    env.count != some x && env.obj.map Prod.fst != some x

def big : Reader Int
  | .bigint n :: xs => some (n,xs)
  | .sign true :: .bigint n :: xs => some (-n,xs)
  | _ => none

-- In the permitted addition and subtraction forms each operand is
-- exact. The final sum alone can need rounding to nearest, ties to even.
def signed (negative : Bool) (magnitude : Nat) : Number :=
  let rounded := Number.ofNat magnitude
  if negative then rounded.negate else rounded

def numeric (negative : Bool) : Reader Number
  | .word "Infinity" :: xs => some (if negative then .negInfinity else .posInfinity,xs)
  | .word "NaN" :: xs => some (.nan,xs)
  | .word "Number" :: .dot :: .word "MIN_VALUE" :: xs =>
    let n := Number.ofBits 1
    some (if negative then n.negate else n,xs)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .sign minus :: .decimal n :: xs =>
    if minus = negative ∧ n ≤ 2^53 then some (signed negative (9007199254740991 + n),xs)
    else none
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: xs =>
    some (signed negative 9007199254740991,xs)
  | .decimal n :: xs =>
    if n < 10^20 then some (signed negative n,xs) else none
  | .fraction m e :: xs => do return (← Decimal.ofParts negative m e,xs)
  | _ => none

def literal : Reader Datum
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | .word "null" :: xs => some (.null,xs)
  | .text t :: xs => some (.text t,xs)
  | .bigint n :: xs => some (.big n,xs)
  | .sign true :: .bigint n :: xs => some (.big (-n),xs)
  | .sign minus :: xs => do
    let (n,tail) ← numeric minus xs
    return (.number n,tail)
  | xs => do
    let (n,tail) ← numeric false xs
    return (.number n,tail)

def failBody : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: xs => do
    let tail := match xs with | .text _ :: rest => rest | _ => xs
    let .rp :: .semi :: .rc :: rest := tail | none
    return rest
  | _ => none

def returned : Reader Datum
  | .word "return" :: xs => do
    let (d,.semi :: .rc :: tail) ← literal xs | none
    return (d,tail)
  | _ => none

def body (env : Scope) : Reader Hook
  | .word "if" :: .lp :: .word flag :: .rp :: .lc :: .word test :: .gt ::
      .word "false" :: .semi :: xs => do
    guard (env.first = some flag ∧ flag = test)
    let (v,rest) ← returned xs
    return (.once v,← failBody rest)
  | .word name :: .question :: .semi :: xs => do
    guard (env.count = some name)
    let (v,rest) ← returned xs
    return (.count v,rest)
  | .word "throw" :: xs => do return (.fail,← failBody (.word "throw" :: xs))
  | xs => do
    let (v,rest) ← returned xs
    return (.plain v,rest)

inductive Name where
  | exotic | valueOf | toString

def field : Reader Name
  | .word "valueOf" :: xs => some (.valueOf,xs)
  | .word "toString" :: xs => some (.toString,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs =>
    some (.exotic,xs)
  | _ => none

def add (m : Methods) (h : Hook) : Name → Option Methods
  | .exotic => if m.exotic.isNone then some {m with exotic := some h} else none
  | .valueOf => if m.valueOf.isNone then some {m with valueOf := some h} else none
  | .toString => if m.toString.isNone then some {m with toString := some h} else none

def fields (env : Scope) : Nat → Methods → Reader Methods
  | 0,_,_ => none
  | n+1,m,xs => do
    let (f,.colon :: .word "function" :: .lp :: .rp :: .lc :: xs) ← field xs | none
    let (action,xs) ← body env xs
    let methods ← add m action f
    match xs with
    | .rc :: tail | .comma :: .rc :: tail => return (methods,tail)
    | .comma :: tail => fields env n methods tail
    | _ => none

def arg (env : Scope) : Reader Arg
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | .lc :: xs => do
    let (m,tail) ← fields env 3 {} xs
    return (.object m,tail)
  | xs => do
    if let .word name :: tail := xs then
      if env.text == some name then return (.stringRef,tail)
      if let some (id,m) := env.obj then
        if id == name then return (.object m,tail)
    let (v,tail) ← literal xs
    return (.datum v,tail)

end Parser
end JsProof.Test262.BigIntConversion
