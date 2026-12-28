import Test262FunctionGate

/-! The projected intrinsics are indexed by Realm. A TypeError thrown
by the active built-in has its own realm's constructor. The expected
exception is obtained separately from the assert.throws expression. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardFailure
open Objects.FunctionGate (Method)

inductive Home where
  | here | other
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Route where
  | native (method : Method)
  | reflected
  | savedApply
  | remoteFunction (method : Method)
  deriving Repr, Lean.ToExpr

def Route.home : Route → Home
  | .native _ | .reflected => .here
  | .savedApply | .remoteFunction _ => .other

inductive Argument where
  | value (v : FunctionGate.Literal)
  | array
  | regexp (body : Values.Text)
  deriving Repr, Lean.ToExpr

structure Request where
  path : Route
  inputs : List Argument
  deriving Repr, Lean.ToExpr

structure Probe where
  request : Request
  expected : Home
  deriving Repr, Lean.ToExpr

structure Conditional where
  pattern : Values.Text
  thenMethod : Method
  thenArgs : List Argument
  elseMethod : Method
  elseArgs : List Argument
  deriving Repr, Lean.ToExpr

inductive Script where
  | probes (realm : Bool) (tests : List Probe)
  | conditional (branch : Conditional)
  deriving Repr, Lean.ToExpr

abbrev Program := Script

def Script.realm : Script → Bool
  | .probes remote _ => remote
  | .conditional _ => false

theorem reflectEntry :
    Constructors.Binds (Test262.Properties.standard "Reflect") ["Reflect","apply"]
      ⟨["Reflect"],"apply","apply",3⟩ := by
  apply Constructors.lookup_iff.mp
  rfl

theorem separate : Home.here ≠ Home.other := by intro h; cases h

end JsProof.Test262.ForwardFailure
