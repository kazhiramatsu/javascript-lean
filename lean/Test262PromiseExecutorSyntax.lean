import Test262PromiseMethodLex
import Test262AsyncPromiseIterSyntax

/-!
Closed custom constructors mutate a captured UTF-16 checkpoint. Each callback passed to the capability executor is a fresh empty function. Only callability and the selected channel are observable in this fragment. Omitted arguments and explicit undefined remain distinct in the call log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
open Values (Text)

inductive Param where
  | undef
  | text (s : Text)
  | number (n : Nat)
  | callback
  deriving Repr, Lean.ToExpr

inductive Arguments where
  | noArgs
  | single (arg : Param)
  | both (resolve reject : Param)
  deriving Repr, Lean.ToExpr

inductive Instruction where
  | append (s : Text)
  | invoke (args : Arguments)
  deriving Repr, Lean.ToExpr

abbrev Body := List Instruction

inductive Lookup where
  | missing
  | ordinary
  | throwsOnCall
  | throwsOnGet
  deriving Repr, Lean.ToExpr

inductive Method where
  | group (op : AsyncPromiseIter.Op) (descriptor : Lookup)
  | direct (reject : Bool)
  | dependent
  deriving Repr, Lean.ToExpr

inductive Actual where
  | array (element : Option Nat)
  | object
  | number (value : Nat)
  | omitted
  deriving Repr, Lean.ToExpr

structure Trial where
  method : Method
  argument : Actual
  body : Body
  catches : Bool
  expected : Option Text
  deriving Repr, Lean.ToExpr

structure File where
  pending : Bool
  trials : List Trial
  deriving Repr, Lean.ToExpr

inductive Failure where
  | occupiedResolve
  | occupiedReject
  | badResolve
  | badReject
  deriving Repr, DecidableEq

def Failure.during : Failure → Bool
  | .occupiedResolve | .occupiedReject => true
  | .badResolve | .badReject => false

structure Cells where
  resolve : Param := .undef
  reject : Param := .undef
  deriving Repr

structure Snapshot where
  cells : Cells := {}
  checkpoint : Text := []
  invoked : List Arguments := []
  deriving Repr

structure Completion where
  state : Snapshot
  error : Option Failure
  deriving Repr

end JsProof.Test262.PromiseExecutor
