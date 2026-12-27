import Test262ClassBuild
import Test262GeneratorMetaObserve
import Test262GeneratorMetaGraph
import Test262ClassReturnConstruct

/-!
Function and GeneratorFunction subclasses. No expression is evaluated
by an external JavaScript engine. The source-level constructor arguments
are retained, then separately tokenized as formal parameters and body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)


abbrev Tokens := GeneratorMeta.Tokens
abbrev lexAll := GeneratorMeta.lexAll

inductive Family where
  | ordinary | generator
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.ctor : Family → ObjectId
  | .ordinary => GeneratorMeta.functionCtor
  | .generator => GeneratorMeta.generatorCtor

def Family.base : Family → ObjectId
  | .ordinary => GeneratorMeta.functionProto
  | .generator => GeneratorMeta.generatorBase

inductive Test where
  | property (label : Text) (probe : Probe)
  | prototype (count : Nat) (ownConstructor : Bool) (probe : Probe)
  | call (arg expected : Nat)
  | steps (arg first second : Nat)
  | instanceOf
  deriving Repr, Lean.ToExpr

def Test.helper : Test → Bool
  | .property .. | .prototype .. => true
  | _ => false

structure Program where
  family : Family
  name : String
  args : List Text
  test : Test
  deriving Repr, Lean.ToExpr

inductive Body where
  | empty
  | sum (x y : String)
  | times (x : String) (n : Nat)
  | pair (x y : String) (n : Nat)
  deriving Repr, Lean.ToExpr

structure Code where
  parameters : List String
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read
open GeneratorMeta.Read (take word boolean label descriptor)

def number : GeneratorMeta.Reader Nat
  | ⟨.number n,_⟩::t => if n < 65536 then some (n,t) else none
  | _ => none

def text : GeneratorMeta.Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def arguments : Nat → GeneratorMeta.Reader (List Text)
  | _,⟨.rp,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← text t
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← arguments n (← take [.comma] t)
    return (x::xs,t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def endCheck (t : Tokens) := do take [.semi] (← label t)

def verify (fn : String) (t : Tokens) : Option (Text × Probe × Tokens) := do
  let (k,t) ← text (← take [.word "verifyProperty",.lp,.word fn,.comma] t)
  let (q,t) ← descriptor t
  return (k,q,← take [.rp,.semi] t)

def prototype (fn : String) (t : Tokens) : Option Test := do
  let (n,t) ← number (← take [.word "Object",.dot,.word "keys",.lp,.word fn,.dot,
    .word "prototype",.rp,.dot,.word "length",.comma] (← same t))
  let (b,t) ← boolean (← take [.word fn,.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .lp,.str (GeneratorMeta.ascii "constructor"),.rp,.comma] (← same (← endCheck t)))
  let (k,q,[]) ← verify fn (← endCheck t) | none
  guard (decide (k = GeneratorMeta.ascii "prototype"))
  return .prototype n b q

def call (fn : String) (t : Tokens) : Option Test := do
  let (arg,t) ← number (← take [.word fn,.lp] (← same t))
  let (expect,t) ← number (← take [.rp,.comma] t)
  let [] ← endCheck t | none
  return .call arg expect

def stepValue (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "value",.comma]
    (← same t))
  return (n,← endCheck t)

def steps (fn : String) (t : Tokens) : Option Test := do
  let (arg,t) ← number (← take [.word "var",.word "iter",.eq,.word fn,.lp] t)
  let (x,t) ← stepValue (← take [.rp,.semi] t)
  let (y,[]) ← stepValue t | none
  return .steps arg x y
end Read
end JsProof.Test262.ClassDynamic
