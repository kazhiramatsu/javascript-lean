import Test262IntlLegacyUnwrap
import Test262IntlConstructionSyntax

/-!
Keep both names in Object.create and Object.defineProperty for
independent comparison. The sole local binding cannot shadow any
service or built-in. Preserve return, throw and arrow restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacy
open Values Objects


open Intl.Legacy (Family)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Program where
  poisoned : Family
  called : Family
  member : Option Member
  deriving Repr, Lean.ToExpr

namespace Read

def family : PromiseMethod.Reader Family := fun ts => do
  let (name,t) ← IntlConstruction.Read.service ts
  match name with
  | .dateTime => return (.date,t)
  | .number => return (.number,t)
  | _ => none

def define : PromiseMethod.Reader Family := fun ts => do
  let (f,t) ← family (← take [.word "Object",.dot,.word "defineProperty",.lp] ts)
  let t ← take [.comma,.word "Symbol",.dot,.word "hasInstance",.comma,.lc,
    .word "get",.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi] t
  return (f,t)

def receiver (name : String) (ts : Tokens) : Option Program := do
  guard (name = "dtf" ∨ name = "nf")
  let (called,t) ← family (← take [.eq,.word "Object",.dot,.word "create",.lp] ts)
  let (f,t) ← define (← take [.dot,.word "prototype",.rp,.semi] t)
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] t | none
  let t ← take [.word name,.dot] t
  let member ← if let some [] := take [.word "format",.rp,.semi] t then
    some Member.format
  else do
    let [] ← take [.word "resolvedOptions",.lp,.rp,.rp,.semi] t | none
    some Member.options
  return ⟨f,called,some member⟩

end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "const",_⟩::⟨.word name,_⟩::t := ts then return ← Read.receiver name t
  let (f,t) ← Read.define ts
  let (called,t) ← Read.family t
  let [] ← take [.lp,.rp,.semi] t | none
  return ⟨f,called,none⟩

def verify (p : Program) := decide (p.poisoned = p.called)

def Passed (p : Program) :=
  p.poisoned = p.called ∧ match p.member with
    | none => Fresh p.called
    | some m => Unbranded p.called m

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨of_decide_eq_true ok,?_⟩
  cases p.member with
  | none => exact fresh _
  | some m => exact unwrapped _ m
end JsProof.Test262.IntlLegacy
