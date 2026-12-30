import Test262UsingAbortedLex
import Test262UsingConstantRead

/-!
Parse initializer names and assertion operands independently. The exact variable names isolate four lexical constants, two pairs of shadowed resource bindings and one var counter. A line terminator before postfix increment is forbidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingShadow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := UsingAborted.lexAll

inductive Name where
  | outerX | outerY | innerX | innerY
  deriving DecidableEq, Repr, Lean.ToExpr

structure Slots (α : Type) where
  outerX : α
  outerY : α
  innerX : α
  innerY : α
  deriving Repr, Lean.ToExpr

def Slots.select (set : Slots α) : Name → α
  | .outerX => set.outerX
  | .outerY => set.outerY
  | .innerX => set.innerX
  | .innerY => set.innerY

structure Program where
  async : Bool
  assigned : Slots Name
  expect : Slots Name
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncFromSync (take start tight)

def value : Tokens → Option (Name × Tokens)
  | ⟨.word "outer_x",_⟩::t => some (.outerX,t)
  | ⟨.word "outer_y",_⟩::t => some (.outerY,t)
  | ⟨.word "inner_x",_⟩::t => some (.innerX,t)
  | ⟨.word "inner_y",_⟩::t => some (.innerY,t)
  | _ => none

def resource (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word x] t
  take [.semi] (← UsingConstant.Read.rhs t)

def binding (async : Bool) (x : String) (t : Tokens) : Option (Name × Tokens) := do
  let t ← if async then start "await" t else some t
  let (v,t) ← value (← take [.word x,.eq] (← start "using" t))
  return (v,← take [.semi] t)

def check (x : String) (t : Tokens) : Option (Name × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma] t
  let (v,t) ← value t
  return (v,← take [.rp,.semi] t)

def before (t : Tokens) : Option Tokens := do
  let t ← resource "outer_y" (← resource "outer_x" t)
  let t ← resource "inner_y" (← resource "inner_x" t)
  take [.lc] t

def startLoop (t : Tokens) :=
  take [.word "var",.word "i",.eq,.number 0,.semi,.word "for",.lp] t

def loopBody (t : Tokens) : Option Tokens := do
  let t ← take [.word "i",.word "<",.number 1,.semi,.word "i"] t
  take [.increment,.rp,.lc] (← tight t)

def block (a : Bool) (t : Tokens) : Option Program := do
  let (ox,t) ← binding a "x" (← before t)
  let (oy,t) ← binding a "y" t
  let (ix,t) ← binding a "x" (← startLoop t)
  let (iy,t) ← binding a "y" (← loopBody t)
  let (c,t) ← check "x" t
  let (d,t) ← check "y" t
  let (b,t) ← check "x" (← take [.rc] t)
  let (e,t) ← check "y" t
  let [] ← take (if a then [.rc,.rc,.rp,.semi] else [.rc]) t | none
  return ⟨a,⟨ox,oy,ix,iy⟩,⟨b,e,c,d⟩⟩

end Read

def parse (t : Tokens) : Option Program :=
  let worker := UsingScope.Read.asyncHead t
  Read.block worker.isSome (worker.getD t)
end JsProof.Test262.UsingShadow
