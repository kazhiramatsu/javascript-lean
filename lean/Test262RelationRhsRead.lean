import Test262RelationBrandParse
import Test262RealmNames

/-!
The ShiftExpression belongs to the right operand. No source-dependent names are assumed unbound beyond the single checked harness-fresh spelling. The catch, assignment and both comparisons are mandatory and mode independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationRhs
open RelationBrand (Tokens Token)
open RelationBrand.Read (take introC hidden)

def lex := RelationBrand.lex

inductive Operand where
  | shiftObject (amount : Nat)
  | missing (id : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Fault where
  | type | reference
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  operand : Operand
  expected : Fault
  deriving Repr, DecidableEq, Lean.ToExpr

def unbound (id : String) :=
  id == "test262unresolvable" && Realm.available id &&
    !["C","caught","error","arguments"].contains id

theorem fresh : unbound "test262unresolvable" = true := by rfl

def rhs : Tokens → Option (Operand × Tokens)
  | .basic ⟨.lc,_⟩::.basic ⟨.rc,_⟩::.shift::.basic ⟨.number amount,_⟩::t => do
    guard (amount ≤ 9007199254740991)
    pure (.shiftObject amount,t)
  | .basic ⟨.word name,_⟩::t => do
    guard (unbound name)
    pure (.missing name,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "caught",.eq,.word "null",.semi] ts
  let t ← introC t
  let t ← take [.word "constructor",.lp,.rp,.lc,.word "try",.lc] t
  let (operand,t) ← rhs (← take [.word "in"] (← hidden "field" t))
  let t ← take [.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
    .word "caught",.eq,.word "error",.semi,.rc,.rc,.rc] t
  let t ← take [.word "new",.word "C",.lp,.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "caught",.comma,.word "null",.rp,.semi] t
  let t ← take [.word "caught",.dot,.word "constructor",.comma] (← RelationBrand.Read.same t)
  let .basic ⟨.word expected,_⟩::t := t | none
  let [] ← take [.rp,.semi] t | none
  match expected with
  | "TypeError" => pure ⟨operand,.type⟩
  | "ReferenceError" => pure ⟨operand,.reference⟩
  | _ => none

end JsProof.Test262.RelationRhs
