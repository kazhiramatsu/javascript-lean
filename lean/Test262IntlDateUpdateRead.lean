import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
An independently parsed getDate and setDate invocation followed by four source-level typeof assertions. Reject any changed receiver, increment, assertion kind or missing semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateUpdate
open Values Objects


open IntlDateFraction (take Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDateFraction.lexAll

inductive End where
  | x | y
  deriving DecidableEq, Repr, Lean.ToExpr

def endpoint : Reader End
  | ⟨.word "x",_⟩::ts => some (.x,ts)
  | ⟨.word "y",_⟩::ts => some (.y,ts)
  | _ => none

structure Assertion where
  parts : Bool
  expected : Text
  first : End
  second : End
  deriving DecidableEq, Repr, Lean.ToExpr

def assertion : Reader Assertion := fun ts => do
  let ⟨.str want,_⟩::ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts | none
  let ⟨.word method,_⟩::ts ← take [.comma,.word "typeof",.word "dtf",.dot] ts | none
  guard (method = "formatRange" ∨ method = "formatRangeToParts")
  let (l,ts) ← endpoint (← take [.lp] ts)
  let (r,ts) ← endpoint (← take [.comma] ts)
  return (⟨decide (method = "formatRangeToParts"),want,l,r⟩,← take [.rp,.rp,.semi] ts)

structure Program where
  parts : Bool
  rows : List Assertion
  deriving Repr,Lean.ToExpr

def allocation (k : String) := take [.word "var",.word k,.eq,.word "new",.word "Date",.lp,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "dtf",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.rp,.semi] ts
  let t ← allocation "y" (← allocation "x" t)
  let t ← take [.word "x",.dot,.word "setDate",.lp,.word "y",.dot,.word "getDate",.lp,.rp,
    .plus,.number 1,.rp,.semi] t
  let (a,t) ← assertion t
  let (b,t) ← assertion t
  let (c,t) ← assertion t
  let (d,t) ← assertion t
  guard t.isEmpty
  return ⟨a.parts,[a,b,c,d]⟩

end JsProof.Test262.IntlDateUpdate
