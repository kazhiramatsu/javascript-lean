import Test262DataViewPrimitiveMethods

/-! Closed number-hint coercion scripts. Each assertion builds a fresh
object literal with distinct keys. Function bodies return a pure
value or throw an instance of one of the two declared error kinds.
No names from the surrounding Script can be captured by accident. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.DataViewPrimitive
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := DataViewNumericScan.lexAll

inductive Expected where
  | value (n : Int) | range | typeError | raised (e : Exception)
  deriving Repr, Lean.ToExpr

structure Test where
  format : Objects.DataViews.Format
  hooks : Hooks
  expected : Expected
  deriving Repr, Lean.ToExpr

structure Scope where
  buffer : String
  view : String
  poison : String
  custom : String
  deriving Repr, Lean.ToExpr

structure Program where
  scope : Scope
  size : Nat
  start : Nat
  length : Option Nat
  stores : List (Nat × Nat)
  tests : List Test
  deriving Repr, Lean.ToExpr

def Scope.names (s : Scope) := [s.buffer,s.view,s.poison,s.custom]

def namesOK : List String → Bool
  | [] => true
  | id :: ids => DataViewRange.Parser.localId id && !ids.contains id && namesOK ids

namespace Parser

def body (s : Scope) : Reader Body
  | .word "return" :: .decimal n :: .semi :: .rc :: rest =>
    if n ≤ 2^53 then some (.number n,rest) else none
  | .word "return" :: .lc :: .rc :: .semi :: .rc :: rest => some (.object,rest)
  | .word "return" :: .word "Object" :: .lp :: .decimal n :: .rp :: .semi :: .rc :: rest =>
    if n ≤ 2^53 then some (.wrapped n,rest) else none
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .rp :: .semi :: .rc :: rest =>
    if ctor = s.custom then some (.custom,rest)
    else if ctor = "Test262Error" then some (.harness,rest)
    else none
  | _ => none

def field (s : Scope) : Reader Field
  | .word "undefined" :: rest => some (.undef,rest)
  | .word "null" :: rest => some (.null,rest)
  | .decimal n :: rest => if n ≤ 2^53 then some (.number n,rest) else none
  | .lc :: .rc :: rest => some (.inert,rest)
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (b,tail) ← body s xs
    return (.method b,tail)
  | .word id :: rest => if id = s.poison then some (.poison,rest) else none
  | _ => none

def assign (h : Hooks) (k : DataViewBytes.HookName) (v : Field) : Option Hooks := do
  match k with
  | .valueOf =>
    guard h.valueOf.isNone
    return {h with valueOf := some v}
  | .toString =>
    guard h.toString.isNone
    return {h with toString := some v}
  | .toPrimitive =>
    guard h.exotic.isNone
    return {h with exotic := some v}

def hooks (s : Scope) : Nat → Hooks → Reader Hooks
  | _,h,.rc :: rest => some (h,rest)
  | 0,_,_ => none
  | n+1,h,ts => do
    let (k,.colon :: xs) ← DataViewBytes.Parser.hook ts | none
    let (v,xs) ← field s xs
    let updated ← assign h k v
    match xs with
    | .rc :: rest => return (updated,rest)
    | .comma :: rest => hooks s n updated rest
    | _ => none

def call (s : Scope) : Reader (Objects.DataViews.Format × Hooks)
  | .word name :: .dot :: .word fn :: .lp :: .lc :: xs => do
    guard (name = s.view)
    let op ← DataViewTable.lookup fn
    guard (!op.write && op.format.big)
    let (literal,.rp :: rest) ← hooks s 3 {} xs | none
    return ((op.format,literal),rest)
  | _ => none

def expected (s : Scope) (name : String) : Option Expected :=
  if name = s.custom then some (.raised .custom)
  else match name with
    | "Test262Error" => some (.raised .harness)
    | "TypeError" => some .typeError
    | "RangeError" => some .range
    | _ => none

def test (s : Scope) : Reader Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((f,h),.comma :: .bigint n :: rest) ← call s xs | none
    return (⟨f,h,.value n⟩,← AccessorScripts.Parser.endAssertion rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((f,h),.semi :: .rc :: rest) ← call s xs | none
    return (⟨f,h,← expected s ctor⟩,← AccessorScripts.Parser.endAssertion rest)
  | _ => none

def tests (s : Scope) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (one,rest) ← test s ts
    return one :: (← tests s n rest)

end Parser
end JsProof.Test262.DataViewPrimitive
