import Test262ReferencePrimitiveTrap

/-!
Both profiles execute the four actions in source order. Realm creation supplies disjoint intrinsic identities. A foreign read gets its primitive through the foreign global binding. Foreign assignments occur in non-strict indirect eval. A successful trap must make the underlying [[Set]] return true, independent of outer strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)

inductive Operation where
  | read (assigned expected : Text)
  | write (expected : Nat) (note : Text)
  deriving Lean.ToExpr

structure Step where
  kind : Family
  operation : Operation
  deriving Lean.ToExpr

structure Program where
  remote : Bool
  writing : Bool
  steps : List Step
  deriving Lean.ToExpr

def value (remote : Bool) (h : Heap) (v : V) : Option (V × Heap) := do
  if !remote then return (v,h)
  let (.normal true,t) ← Objects.set inert h 11 (key "value") v (.object 11) 2 | none
  let (.normal x,u) ← Objects.get inert t 11 (key "value") (.object 11) 1 | none
  pure (x,u)

def read (remote : Bool) (f : Family) (assigned expected : Text) (h : Heap) :
    Option Heap := do
  let i := proto remote f
  let (.normal true,t) ← Objects.set inert h i targetKey (.primitive (.text assigned))
    (.object i) 2 | none
  let v := Family.base false remote f
  let (x,s) ← value remote t v
  guard (x = v)
  let (.normal result,u) ← Invocation.getV (ops remote) s x targetKey | none
  guard (result = .primitive (.text expected))
  pure u

def observed (remote : Bool) (f : Family) (h : Heap) : Event :=
  ⟨register h f,targetKey,rhs,Family.base true remote f⟩

def intercept (remote : Bool) (f : Family) (h : Heap) :=
  PrimitivePut.store (realm remote) hooks inert h (Family.base true remote f) targetKey rhs 3

def assign (remote : Bool) (f : Family) (expected : Nat) (h : Heap) :
    Option Heap := do
  let s ← install remote f h
  let (.normal true,t) ← intercept remote f s | none
  guard (t.extra.events = observed remote f h :: h.extra.events)
  let actual ← count t f
  guard (actual = num expected)
  pure t

def step (remote writing : Bool) (h : Heap) : Step → Option Heap
  | ⟨kind,.read supplied expected⟩ =>
    if writing then none else read remote kind supplied expected h
  | ⟨kind,.write expected _⟩ =>
    if writing then assign remote kind expected h else none

def steps (remote writing : Bool) : Heap → List Step → Option Heap
  | h,[] => some h
  | h,x::xs => do steps remote writing (← step remote writing h x) xs

def run (p : Program) := steps p.remote p.writing (initial p.writing) p.steps

def check (remote : Bool) (p : Program) := decide (p.remote = remote) && (run p).isSome

def referenceStrict (strict remote : Bool) := strict && !remote

end JsProof.Test262.ReferencePrimitive
