import Test262DateTextBrandIterator
import Test262RegExpParse
import Test262RegExpScan
import Test262Decimal

/-! Two ordinary Script for-of loops over immutable dense literals.
The callback closes over the matching var and has no user code before
its direct throw test. Patterns have nonempty alphabetic bodies. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

abbrev lexAll := RegExpScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  pattern : String
  values : List Primitive
  first : Bool
  second : Bool
  deriving Lean.ToExpr

def noBreak : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "=>",_,true⟩ :: _ => false
  | _::ts => noBreak ts

def spelling : List Char → Bool
  | ['/'] => true
  | c :: rest => c.isAlpha && spelling rest
  | [] => false

def safePattern (s : String) : Bool :=
  match bytes s with
  | '/' :: c :: rest => c.isAlpha && spelling rest
  | _ => false

def objects : Tokens → Option (String × Tokens)
  | .lc :: .rc :: .comma :: .lb :: .rb :: .comma :: .word token :: .comma ::
    .word "Date" :: .dot :: .word "prototype" :: .comma ::
    .word "new" :: .word "Proxy" :: .lp :: .word "new" :: .word "Date" :: .lp ::
    .rp :: .comma :: .lc :: .rc :: .rp :: .rb :: .rp :: ts => do
      guard (safePattern token)
      return (token,ts)
  | _ => none

def primitive : Tokens → Option (Primitive × Tokens)
  | .word "null" :: ts => some (.value .null,ts)
  | .word "undefined" :: ts => some (.value .undef,ts)
  | .decimal n :: ts => do
    guard (n ≤ 9007199254740991)
    return (.value (.number (.ofNat n)),ts)
  | .fraction n e :: ts => do
    let x ← Decimal.ofParts false n e
    return (.value (.number x),ts)
  | .word "true" :: ts => some (.value (.flag true),ts)
  | .word "false" :: ts => some (.value (.flag false),ts)
  | .text s :: ts => some (.value (.text s),ts)
  | .word "Symbol" :: .dot :: .word "iterator" :: ts => some (.iterator,ts)
  | _ => none

def items : Nat → Tokens → Option (List Primitive × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← primitive ts
    match rest with
    | .rb :: .rp :: tail => return ([x],tail)
    | .comma :: tail =>
      let (xs,last) ← items n tail
      return (x::xs,last)
    | _ => none

def beginLoop (name : String) : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word v :: .word "of" :: .lb :: ts =>
    if v = name then some ts else none
  | _ => none

def body (name : String) : Tokens → Option (Bool × Tokens)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
    .lp :: .rp :: .word "=>" :: .word "Date" :: .dot :: .word "prototype" :: .dot ::
    .word "toString" :: .dot :: .word "call" :: .lp :: .word v :: .rp :: .rp ::
    .semi :: ts => do
      guard (v == name && (err == "TypeError" || err == "RangeError"))
      return (err == "TypeError",ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (noBreak ts)
  let (rx,tail) ← objects (← beginLoop "thisValue" (ts.map Lex.Token.kind))
  let (a,rest) ← body "thisValue" tail
  let (xs,last) ← items 16 (← beginLoop "prim" rest)
  let (b,[]) ← body "prim" last | none
  return ⟨rx,xs,a,b⟩

end JsProof.Test262.DateTextBrand
