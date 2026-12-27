import Test262ClassBuild
import Test262PrimitiveConstructRun
import Test262GeneratorMetaObserve
import ObjectStringTrim
import ObjectExoticPrimitive

/-!
Derived constructors for pristine Object, Boolean and String, and the
heritage-only Symbol check. Source roles are disjoint. No declaration
can replace an intrinsic or the assertion helpers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

abbrev Tokens := GeneratorMeta.Tokens
abbrev lexAll := GeneratorMeta.lexAll

inductive Expression where
  | localVar
  | prototype
  | valueOf
  | trim
  deriving Repr, Lean.ToExpr

inductive Command where
  | create (name : String) (v : Option Datum)
  | test (same : Bool) (name : String) (e : Expression) (v : V)
  | length (name : String) (probe : Probe)
  deriving Repr, Lean.ToExpr

def Command.uses : Command → Bool
  | .length .. => true
  | _ => false

def Command.observes : Command → Bool
  | .create .. => false
  | _ => true

structure Program where
  name : String
  brand : Brand
  commands : List Command
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.commands.any Command.uses

namespace Read
open GeneratorMeta.Read (take word label descriptor datum)

def bound : GeneratorMeta.Reader String := fun t => do
  let (x,t) ← word t
  guard (["b1","b2","obj","s","s1","s2"].contains x)
  return (x,t)

def brand (t : Tokens) : Option (Brand × Tokens) := do
  let (x,t) ← word t
  let b ← ([Brand.ordinary,.boolean,.string,.symbol].find? (fun b => decide (b.label = x)))
  return (b,t)

def create (cls : String) (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← bound (← take [.word "var"] t)
  let t ← take [.eq,.word "new",.word cls,.lp] t
  if let some t := take [.rp,.semi] t then return (.create x none,t)
  let (d,t) ← datum t
  return (.create x (some d),← take [.rp,.semi] t)

def test (t : Tokens) : Option (Command × Tokens) := do
  let (op,t) ← word (← take [.word "assert",.dot] t)
  guard (["sameValue","notSameValue"].contains op)
  let t ← take [.lp] t
  let same := op == "sameValue"
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← bound t
    let t ← take [.rp,.comma,.word "Object",.dot,.word "prototype"] t
    return (.test same x .prototype (.object Brand.ordinary.prototype),← take [.semi] (← label t))
  let (x,t) ← bound t
  let extract := take [.dot,.word "valueOf",.lp,.rp] t
  let trim := take [.dot,.word "trim",.lp,.rp] t
  let op := if extract.isSome then Expression.valueOf else if trim.isSome then .trim else .localVar
  let (d,t) ← datum (← take [.comma] (extract.getD (trim.getD t)))
  return (.test same x op (.primitive d),← take [.semi] (← label t))

def length (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← bound (← take [.word "verifyProperty",.lp] t)
  let (q,t) ← descriptor (← take [.comma,.str (GeneratorMeta.ascii "length")] t)
  return (.length x q,← take [.rp,.semi] t)

def commands (cls : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← create cls t <|> test t <|> length t
    return x::(← commands cls n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (x,t) ← GeneratorMeta.Read.word (← GeneratorMeta.Read.take [.word "class"] t)
  guard (["Bln","S","Obj"].contains x)
  let (b,t) ← Read.brand (← GeneratorMeta.Read.take [.word "extends"] t)
  let cmds ← Read.commands x 16 (← GeneratorMeta.Read.take [.lc,.rc] t)
  if b = .symbol then guard cmds.isEmpty else guard (cmds.any Command.observes)
  return ⟨x,b,cmds⟩
end JsProof.Test262.ClassBoxed
