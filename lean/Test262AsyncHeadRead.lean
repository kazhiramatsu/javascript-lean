import Test262BindingLex
import Test262AsyncEdgeValue

/-!
A single lexical binding called async, a non-generator async function,
and a for-await-of statement whose assignment target is that lexical
binding. Arrays contain nonnegative safe-integer literals without holes.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open Destructuring.Read (take)
open AsyncEdge (Safe)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

structure Program where
  values : List Nat
  expected : Option Nat
  deriving Lean.ToExpr, DecidableEq

def Program.SafeInput (p : Program) : Prop :=
  p.values.length < 4294967296 ∧ Safe p.values.getLast? ∧ Safe p.expected ∧
  ∀ v ∈ p.values, v ≤ 2^53

instance (p : Program) : Decidable p.SafeInput := by
  unfold Program.SafeInput
  infer_instance

def items : Nat → Destructuring.Reader (List Nat)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: ts => some ([],ts)
  | n+1,⟨.number v,_⟩ :: ts => do
    if let some tail := take [.rb] ts then return ([v],tail)
    let (vs,tail) ← items n (← take [.comma] ts)
    return (v :: vs,tail)
  | _,_ => none

def expectation : Destructuring.Reader (Option Nat)
  | ⟨.word "undefined",_⟩ :: ts => some (none,ts)
  | ⟨.number v,_⟩ :: ts => some (some v,ts)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ⟨.word "function",false⟩ :: ts ← take [.word "let",.word "async",.semi,.word "async"] ts | none
  let ts ← take [.word "fn",.lp,.rp,.lc,.word "for",.word "await",.lp,.word "async",
    .word "of",.lb] ts
  let (vs,ts) ← items (ts.length + 1) ts
  let ⟨.arrow,false⟩ :: ts ← take [.rp,.semi,.rc,.word "fn",.lp,.rp,.dot,
    .word "then",.lp,.lp,.rp] ts | none
  let (expected,ts) ← expectation (← take [.word "assert",.dot,.word "sameValue",
    .lp,.word "async",.comma] ts)
  let [] ← take [.rp,.comma,.word "$DONE",.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] ts | none
  return ⟨vs,expected⟩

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

end JsProof.Test262.AsyncHead
