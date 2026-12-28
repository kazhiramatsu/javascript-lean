import ObjectDynamicFunction
import Test262ForwardArgumentsCall
import Test262NumericText

/-! Closed Script environment for the ordinary Function constructor.
No callback observes the identity of this. Its only effects are a
primitive throw, a write to a declared variable or a checked integer
increment. Repeated arguments carry a captured callback even after
its outer binding has been reassigned. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction
open Values (Datum Text)

inductive Scalar where
  | natural (n : Nat)
  | literal (d : Datum)
  deriving Repr, Lean.ToExpr

def Scalar.value : Scalar → Datum
  | .natural n => .number (.ofNat n)
  | .literal v => v

def Scalar.print : Scalar → Option Text
  | .natural n => do
    guard (decide (n ≤ 9007199254740991))
    return NumberText.digits n
  | .literal (.number n) => NumberText.render n
  | .literal (.text s) => some s
  | .literal (.flag true) => some (Assignments.ascii "true")
  | .literal (.flag false) => some (Assignments.ascii "false")
  | .literal .null => some (Assignments.ascii "null")
  | .literal .undef => some (Assignments.ascii "undefined")
  | _ => none

def Scalar.string : Scalar → Bool
  | .literal (.text _) => true
  | _ => false

def checkedAppend (a b : Text) : Option Text := do
  guard (decide (a.length + b.length ≤ 9007199254740991))
  return a ++ b

def plus (a b : Scalar) : Option Scalar := do
  if a.string || b.string then
    return .literal (.text (← checkedAppend (← a.print) (← b.print)))
  let .natural x := a | none
  let .natural y := b | none
  guard (decide (x+y ≤ 9007199254740991))
  return .natural (x+y)

inductive Method where
  | constant (value : Scalar)
  | raise (error : Scalar)
  | set (key : String) (value result : Scalar)
  | counter (key : String) (stem : Text)
  deriving Repr, Lean.ToExpr

inductive Item where
  | primitive (value : Scalar)
  | boxed (value : Scalar)
  | plain
  | custom (action : Method)
  deriving Repr, Lean.ToExpr

def missing : Item := .primitive (.literal .undef)
abbrev Environment := List (String × Item)

structure Trace where
  bindings : Environment
  calls : List Method := []

abbrev ActionOf (X A : Type) := Action Trace Scalar X A

def write (s : Trace) (x : String) (v : Item) : Option Trace := do
  guard (s.bindings.lookup x).isSome
  return {s with bindings := (x,v)::s.bindings}

def applyMethod : ActionOf Method Scalar := fun s m =>
  let t := {s with calls := m::s.calls}
  match m with
  | .constant v => some (.ok v,t)
  | .raise e => some (.abrupt e,t)
  | .set x v result => do return (.ok result,← write t x (.primitive v))
  | .counter x stem => do
    let .primitive (.natural n) ← s.bindings.lookup x | none
    guard (decide (n < 9007199254740991))
    let u ← write t x (.primitive (.natural (n+1)))
    return (.ok (.literal (.text (← checkedAppend stem (NumberText.digits (n+1))))),u)

theorem set_then_throw {s : Trace} {x : String} {v result e : Scalar} {old : Item}
    (existsVar : s.bindings.lookup x = some old) :
    visit applyMethod s [.set x v result,.raise e] =
      some (.abrupt e,⟨(x,.primitive v)::s.bindings,.raise e::.set x v result::s.calls⟩) := by
  rw [visit,applyMethod]
  dsimp only [write]
  rw [existsVar]
  rfl

def toPrimitive : ActionOf Item Scalar
  | s,.primitive p | s,.boxed p => some (.ok p,s)
  | s,.plain => some (.ok (.literal (.text (Assignments.ascii "[object Object]"))),s)
  | s,.custom m => applyMethod s m

def toText : ActionOf Item Text := fun s v => do
  match ← toPrimitive s v with
  | (.abrupt e,t) => return (.abrupt e,t)
  | (.ok p,t) => return (.ok (← p.print),t)

theorem first_throws (s : Trace) (e : Scalar) (later : List Item) :
    visit toText s (.custom (.raise e)::later) =
      some (.abrupt e,{s with calls := .raise e :: s.calls}) := rfl

end JsProof.Test262.DynamicFunction
