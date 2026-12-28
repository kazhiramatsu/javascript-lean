import ObjectFunctionDispatch
import Test262BoundInvocationTerms

/-! Ordinary [[Call]] on a receiver supplied to call or apply.
A literal function inherits the Script's strictness. The admitted
dynamic Function bodies contain no strict directive. A direct eval
inherits strictness and cannot declare bindings in this fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardReceiver
open Values (Text Datum)

inductive Origin where
  | literal
  | alias (name : String)
  | implicitGlobal (name : String)
  | compiled
  deriving Repr, Lean.ToExpr

def Origin.dynamic : Origin → Bool
  | .compiled => true
  | _ => false

structure Target where
  origin : Origin
  key : String
  value : Datum
  returnsThis : Bool
  deriving Repr, Lean.ToExpr

def Target.strict (b : Target) (strict : Bool) := strict && !b.origin.dynamic

inductive Seed where
  | literal (value : Datum)
  | object
  | boxed (value : Datum)
  | function
  deriving Repr, Lean.ToExpr

inductive Argument where
  | direct (value : Datum)
  | reference (name : String)
  deriving Repr, Lean.ToExpr

inductive Method where
  | call | apply
  deriving Repr, Lean.ToExpr

def Method.request : Method → Objects.FunctionDispatch.Request
  | .call => .call []
  | .apply => .apply .undef

inductive Surround where
  | direct
  | eval
  | iife (name : String)
  | construct (name output : String)
  deriving Repr, Lean.ToExpr

structure Invocation where
  method : Method
  target : Target
  arg : Argument
  context : Surround
  result : Option String
  deriving Repr, Lean.ToExpr

inductive Base where
  | global
  | binding (x : String)
  deriving Repr, Lean.ToExpr

structure Observation where
  typeof : Bool
  base : Base
  key : Option String
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  subject : Option (String × Seed)
  invoke : Invocation
  checks : List Observation
  deriving Repr, Lean.ToExpr

def Program.dynamic (p : Program) : Bool :=
  p.invoke.target.origin.dynamic ||
  (match p.subject with | some (_,.function) => true | _ => false) ||
  (match p.invoke.context with | .eval => true | _ => false)

def names (p : Program) : List String :=
  let target := match p.invoke.target.origin with | .alias x | .implicitGlobal x => [x] | _ => []
  let subject := match p.subject with | some (x,_) => [x] | _ => []
  let context := match p.invoke.context with
    | .iife x => [x]
    | .construct x y => [x,y]
    | _ => []
  subject ++ target ++ context ++ p.invoke.result.toList

-- Copied properties of the actual global object are disjoint from
-- variable declarations and intrinsic keys in every admitted script.
def reserved (p : Program) : Bool :=
  let xs := names p
  xs.contains p.invoke.target.key || p.checks.any fun c =>
    match c.key with
    | none => false
    | some k => xs.contains k

theorem compiled_sloppy (b : Target) (s : Bool) (compiled : b.origin = .compiled) :
    b.strict s = false := by
  rw [Target.strict,compiled]
  cases s <;> rfl

theorem literal_inherits (b : Target) (s : Bool) (normal : b.origin = .literal) :
    b.strict s = s := by
  rw [Target.strict,normal]
  cases s <;> rfl

end JsProof.Test262.ForwardReceiver
