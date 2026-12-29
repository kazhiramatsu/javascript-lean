import Test262ModuleDeferredProof
import Test262AsyncPromise
import Test262LiveTerms

/-!
A closed, acyclic graph of JavaScript Modules. Link records account for
binding identity and dependencies only. Body effects, suspension and
resumption belong to the evaluator, including for dependencies whose
namespace has not yet been read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Values
open Modules (File Request Item)

inductive Edge where
  | eager (target : String)
  | deferred (target binding : String)
  | named (target external binding : String)
  deriving Repr, DecidableEq

def Edge.request : Edge → Request
  | .eager x | .named x _ _ => {name := x}
  | .deferred x _ => {name := x, deferred := true}

/-- The local namespace binding introduced by import defer can be
    re-exported. Its value is the deferred namespace of the target. -/
def Edge.items : Edge → List Item
  | .eager x => [.request {name := x} .effect]
  | .deferred x n => [.request {name := x, deferred := true} .effect, .declaration n .pure]
  | .named x e n => [.request {name := x} (.named e n)]

inductive Body where
  | setup
  | append (value : Datum)
  | suspend (before after : Datum)
  | publish (name : String) (value : Datum) (before : Option Datum)
  | forward (binding : String) (before : Datum)
  deriving Repr, DecidableEq

def Body.async : Body → Bool
  | .suspend .. => true
  | _ => false

def Body.items : Body → List Item
  | .publish x _ _ => [.declaration x .pure,.publish x x]
  | .forward x _ => [.publish x x]
  | _ => []

structure Dependency where
  edges : List Edge
  body : Body
  deriving Repr, DecidableEq

inductive Step where
  | length (n : Nat)
  | compare (expected : List Datum)
  | clear
  | enter (owner key : String)
  | capture (binding owner key : String)
  | value (owner key : String) (expected : Datum)
  | tag (owner : String) (expected : Text)
  deriving Repr, DecidableEq

def Step.items : Step → List Item
  | .capture x .. => [.declaration x .pure]
  | _ => []

structure Main where
  edges : List Edge
  steps : List Step
  done : Bool
  deriving Repr, DecidableEq

structure Program where
  name : String
  root : Main
  deps : List (String × Dependency)
  deriving Repr, DecidableEq

def Dependency.record (d : Dependency) : Modules.Record :=
  Modules.record (d.edges.flatMap Edge.items ++ d.body.items)

def Main.record (s : Main) : Modules.Record :=
  Modules.record (s.edges.flatMap Edge.items ++ s.steps.flatMap Step.items)

def Program.database (p : Program) : Modules.Table :=
  (p.name, .valid p.root.record) ::
    p.deps.map fun (x,d) => (x, .valid d.record)

def Program.loaded (p : Program) :=
  Modules.load p.database (Modules.loadBudget p.database) [] [p.name]

def Program.find (p : Program) (name : String) := p.deps.lookup name

def Program.interface (p : Program) : Bool :=
  Modules.admissible p.root.record &&
  p.deps.all fun (_,d) => Modules.admissible d.record

/-- Only the admitted decimal, string and integer literals are appended.
    Their JavaScript values are compared with SameValue. -/
def equalLog : List Datum → List Datum → Bool
  | [],[] => true
  | x::xs,y::ys => Harness.same x y && equalLog xs ys
  | _,_ => false

theorem equalLog_iff (xs ys) : equalLog xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalLog]
  | cons x xs ih =>
    cases ys <;> simp [equalLog,Harness.same_iff,ih]

end JsProof.Test262.ModuleDeferredGraph
