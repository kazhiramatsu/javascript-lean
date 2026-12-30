import Test262ClassInnerNameDenied
import ObjectCallConstruct

/-!
All assertions ask for TypeError. Seven write the captured name. The fourth attempts to construct an absent member of the class object, never entering the instance method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Assignment

def uninvoked := clean .method

def member (calls : Calls Unit) (h : Store) :=
  Objects.get calls h 7 m reference h.nodes.length

/-- The expression new (class { m() { ... } }).m() is parsed with the
member access inside the construct expression. The class itself has
no own or inherited m. IsConstructor(undefined) is false. -/
def Lookup :=
  uninvoked.node 6 = some withM ∧
  uninvoked.node 7 = some (constructor "C" 0 1 6) ∧
  Get deny uninvoked 6 m (.object 6) 1 (.normal (.object 8),uninvoked) ∧
  Get deny uninvoked 7 m reference uninvoked.nodes.length (.normal .undef,uninvoked) ∧
  uninvoked.node 9 = none ∧
  ∀ ops : CallSequence.Constructors Unit,
    CallSequence.Constructed ops uninvoked (member deny) [] (.typeError,uninvoked)

theorem lookup : Lookup :=
  ⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,fun _ => CallSequence.construct_iff.mp rfl⟩

/-- Auxiliary observation only. Record keeping in the host is private.
Only a single read with the class as receiver and no arguments can
return normally. -/
def trap : Calls Unit := fun k receiver args h =>
  if k = 9 ∧ receiver = reference ∧ args = [] then (.normal .undef,h)
  else (.throwValue .undef,h)

def observe :=
  let t := (uninvoked.allocate (fn 1 "get m" 0)).2
  t.setNode 1 (FunctionNew.functionParent.put m (.accessor (some 9) none false true))

theorem diagnostic :
    Get trap observe 7 m reference observe.nodes.length (.normal .undef,observe) ∧
    Get trap observe 6 m (.object 6) observe.nodes.length (.normal (.object 8),observe) ∧
    Get trap observe 7 (key "prototype") reference observe.nodes.length
      (.normal (.object 6),observe) ∧
    ∀ ops : CallSequence.Constructors Unit,
      CallSequence.Constructed ops observe (member trap) [] (.typeError,observe) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,fun _ => CallSequence.construct_iff.mp rfl⟩

inductive Origin where
  | body | invalidConstructor
  deriving Lean.ToExpr, Repr, DecidableEq

def cause : Form → Site → Origin
  | .expression,.method => .invalidConstructor
  | _,_ => .body

def observed :=
  [cause .declaration .ctor, cause .expression .ctor,
   cause .declaration .method, cause .expression .method,
   cause .declaration .getter, cause .expression .getter,
   cause .declaration .setter, cause .expression .setter]

theorem grouped : observed = [.body,.body,.body,.invalidConstructor,.body,.body,.body,.body] := rfl

def Legal (f : Form) (s : Site) : Prop :=
  match cause f s with
  | .body => Rejected f s
  | .invalidConstructor => Lookup

theorem all (f : Form) (s : Site) : Legal f s := by
  cases f <;> cases s <;> first | exact lookup | exact if_invoked _ _

end Assignment

end JsProof.Test262.ClassInnerName
