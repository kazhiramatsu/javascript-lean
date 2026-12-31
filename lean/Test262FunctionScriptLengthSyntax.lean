import Test262FunctionStorage
import Test262PropertyHelper

/-! Projection of the fixed fresh-global bindings. Missing local reads
and assignments are rejected. No reference to the factory may precede
the single textual declaration, so hoisting is observationally inert. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

inductive Local where
  | f | g | h
  deriving Lean.ToExpr

def Local.name : Local → String
  | .f => "f"
  | .g => "g"
  | .h => "h"

inductive Place where
  | named (x : Local)
  | prototype
  | invoke
  deriving Lean.ToExpr

inductive Creation where
  | literal (inner : Option String) (formals : List String)
  | invoke
  deriving Lean.ToExpr

inductive Field where
  | value | writable | enumerable | configurable
  deriving Lean.ToExpr

def Field.key : Field → Key
  | .value => FunctionSurface.key "value"
  | .writable => FunctionSurface.key "writable"
  | .enumerable => FunctionSurface.key "enumerable"
  | .configurable => FunctionSurface.key "configurable"

inductive Probe where
  | length (place : Place)
  | own (place : Place)
  | contains (place : Place)
  | erase (place : Place)
  | descriptor (k : Field)
  deriving Lean.ToExpr

inductive Expected where
  | absent | boolean (b : Bool) | natural (n : Nat)
  deriving Lean.ToExpr

def Expected.val : Expected → V
  | .absent => .undef
  | .boolean b => flag b
  | .natural n => num n

inductive Command where
  | factory (ps : List String)
  | bind (declares : Bool) (x : Local) (source : Creation)
  | save (declares : Bool) (place : Place)
  | drop (place : Place)
  | write (place : Place) (n : Nat)
  | define (place : Place) (n : Nat) (cfg : Option Bool)
  | test (p : Probe) (expect : Expected)
  deriving Lean.ToExpr

abbrev Program := List Command

structure State where
  heap : Store
  factory : Option (List String) := none
  f : Option ObjectId := none
  g : Option ObjectId := none
  h : Option ObjectId := none
  desc : Option ObjectId := none

def initial : State :=
  {heap := ⟨[{properties:=[(key "hasOwnProperty",FunctionSurface.intrinsic 2)]},
    {prototype:=some 0,properties:=[(lengthKey,FunctionSurface.info (num 0)),
      (infoName,FunctionSurface.info (FunctionSurface.str ""))]},
    {prototype:=some 1}],()⟩}

def State.ref (s : State) : Local → Option ObjectId
  | .f => s.f
  | .g => s.g
  | .h => s.h

def State.bind (s : State) (i : ObjectId) : Local → State
  | .f => {s with f:=some i}
  | .g => {s with g:=some i}
  | .h => {s with h:=some i}

theorem bound (s : State) (i : ObjectId) (x : Local) : (s.bind i x).ref x = some i := by
  cases x <;> rfl

end JsProof.Test262.FunctionScriptLength
