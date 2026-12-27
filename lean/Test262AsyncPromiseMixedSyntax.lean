import Test262AsyncPromiseInputsProbe
import Test262AsyncPromiseOrderPost

/-!
A list of input computations is evaluated in order. Each computation has a native seed, at most one attached reaction, and an optional same-constructor Promise.resolve. An indexed observer and a final host listener follow the group.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open Values (Text Datum)
open AsyncPromiseOrder (Group State)
open PromiseMethod (Pair)

inductive Atom where
  | number (n : Nat)
  | text (s : Text)
  deriving Repr, Lean.ToExpr

def Atom.value : Atom → Datum
  | .number n => .number (Values.Number.ofNat n)
  | .text s => .text s

inductive Seed where
  | immediate (reject : Bool) (literal : Atom)
  | executor (literal : Atom)
  | nested (literal : Atom)
  deriving Repr, Lean.ToExpr

inductive Arithmetic where
  | plus | times
  deriving Repr, Lean.ToExpr

inductive Operand where
  | literal (x : Atom)
  | argument
  | arithmetic (op : Arithmetic) (rhs : Nat)
  deriving Repr, Lean.ToExpr

structure Body where
  throws : Bool
  expr : Operand
  deriving Repr, Lean.ToExpr

inductive Reaction where
  | thenPair (yes no : Option Body)
  | cleanup (handler : Body)
  deriving Repr, Lean.ToExpr

structure Input where
  seed : Seed
  link : Option Reaction
  wrap : Bool
  deriving Repr, Lean.ToExpr

inductive Watch where
  | same (expected : Atom)
  | joined (unexpected expected : Text)
  | records (specs : List AsyncPromiseInputs.Spec)
  deriving Repr, Lean.ToExpr

structure File where
  values : List Input
  op : AsyncPromiseIter.Op
  watch : Watch
  deriving Repr, Lean.ToExpr

def File.helper (f : File) : Bool :=
  match f.watch with
  | .records _ => true
  | _ => false

structure Rule where
  seed : Seed
  reaction : Reaction
  deriving Repr

abbrev Rules := List (Pair × Rule)

structure Context where
  group : Group
  rules : Rules
  watcher : Pair
  deriving Repr

structure Snapshot where
  context : Context
  state : State
  deriving Repr

def File.initial (f : File) : State := {world := {helpers := f.helper}}

end JsProof.Test262.AsyncPromiseMixed
