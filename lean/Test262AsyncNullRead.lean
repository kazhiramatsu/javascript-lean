import Test262BindingLex
import Test262AsyncEdgeValue

/-!
This source form requires asyncHelpers.js. The only asyncTest argument
is a callable async function. Abrupt completion in that function yields
a rejected promise. Its for-await loop always exits by break.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open Destructuring.Read (take)
open AsyncEdge (Safe)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

inductive Getter where
  | null
  | undef
  | flag
  | raises
  deriving Lean.ToExpr, DecidableEq

structure Program where
  value : Nat
  getter : Getter
  expectedIterations : Nat
  expectedGets : Nat
  deriving Lean.ToExpr, DecidableEq

def Program.SafeInput (p : Program) : Prop :=
  p.value ≤ 2^53 ∧ Safe (some p.expectedIterations) ∧ Safe (some p.expectedGets)

instance (p : Program) : Decidable p.SafeInput := by
  unfold Program.SafeInput
  infer_instance

def nextMethod (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "var",.word "iterationCount",.eq,.number 0,.semi,
    .word "var",.word "returnGets",.eq,.number 0,.semi,
    .word "var",.word "iterable",.eq,.lc,.rc,.semi,.word "iterable",.lb,
    .word "Symbol",.dot,.word "asyncIterator",.rb,.eq,.word "function",.lp,.rp,
    .lc,.word "return"] ts
  let ⟨.lc,false⟩ :: ts := ts | none
  let ⟨.lc,false⟩ :: ts ← take [.word "next",.colon,.word "function",.lp,.rp,
    .lc,.word "return"] ts | none
  let ⟨.number n,_⟩ :: ts ← take [.word "value",.colon] ts | none
  let rest ← take [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma] ts
  return (n,rest)

def completion : Destructuring.Reader Getter
  | ⟨.word "return",_⟩ :: ⟨.word "null",false⟩ :: ts => some (.null,ts)
  | ⟨.word "return",_⟩ :: ⟨.word "undefined",false⟩ :: ts => some (.undef,ts)
  | ⟨.word "return",_⟩ :: ⟨.word "true",false⟩ :: ts => some (.flag,ts)
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ts => do
    return (.raises,← take [.word "Test262Error",.lp,.rp] ts)
  | _ => none

def getter (ts : Tokens) : Option (Getter × Tokens) := do
  let ts ← take [.word "get",.word "return",.lp,.rp,.lc,
    .word "returnGets",.addEq,.number 1,.semi] ts
  let (g,ts) ← completion ts
  let rest ← take [.semi,.rc,.comma,.rc,.semi,.rc,.semi] ts
  return (g,rest)

def checkCounter (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.comma] ts | none
  return (n,← take [.rp,.semi] ts)

def read (ts : Tokens) : Option Program := do
  let (n,ts) ← nextMethod ts
  let (g,ts) ← getter ts
  let ⟨.word "function",false⟩ :: ts ← take [.word "asyncTest",.lp,.word "async"] ts | none
  let ts ← take [.lp,.rp,.lc,.word "for",.word "await",.lp,.word "var",.word "_",
    .word "of",.word "iterable",.rp,.lc,.word "iterationCount",.addEq,.number 1,.semi,
    .word "break",.semi,.rc] ts
  let (iterations,ts) ← checkCounter "iterationCount" ts
  let (gets,ts) ← checkCounter "returnGets" ts
  let [] ← take [.rc,.rp,.semi] ts | none
  return ⟨n,g,iterations,gets⟩

def parse (ts : Tokens) : Option Program := do
  let p ← read ts
  guard p.SafeInput
  return p

theorem parse_safe {ts : Tokens} {p : Program} (h : parse ts = some p) : p.SafeInput := by
  unfold parse at h
  obtain ⟨_,_,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,safe,h⟩ := AsyncEdge.bind_some h
  cases h
  exact AsyncEdge.guard_true safe

end JsProof.Test262.AsyncNull
