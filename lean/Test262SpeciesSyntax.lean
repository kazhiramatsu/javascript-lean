import Test262SpeciesFlatten
import Test262ConstructorCalls
import Test262Methods

/-! Closed Script fragments for ArraySpeciesCreate. Identifiers are
selected by the realm policy. Constructor and species expressions are
separate operations, and object identity is carried through assignments.
No source variation is inferred from an assertion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

abbrev Scalar := SearchScripts.Scalar
abbrev Tokens := SearchScripts.Parser.Tokens
abbrev Reader := SearchScripts.Parser.Reader
abbrev lexAll := AccessorScan.lexAll

inductive Reference where
  | hostArray
  | name (id : String)
  | proxy (record : String)
  | ctor (array : String)
  deriving Lean.ToExpr, Repr

inductive Initializer where
  | scalar (value : Scalar)
  | named (id : String)
  | array (items : List Scalar) (nested : Bool)
  | record (size : Option Nat)
  | routine (arity : Nat) (code : Body)
  | descriptor (code : Body)
  | revocable
  | forward (name : String)
  | foreign (array : Bool)
  deriving Lean.ToExpr, Repr

inductive Method where
  | map
  | filter
  | flat
  | flatMap
  deriving Lean.ToExpr, Repr

def Method.name : Method → String
  | .map => "map"
  | .filter => "filter"
  | .flat => "flat"
  | .flatMap => "flatMap"

def Installed (m : Method) : Prop :=
  Constructors.Binds (Properties.standard "Array") ["Array","prototype",m.name]
    ⟨["Array","prototype"],m.name,m.name,match m with | .flat => 0 | _ => 1⟩

theorem installed (m : Method) : Installed m := by cases m <;> rfl

structure Call where
  method : Method
  receiver : Reference
  borrowed : Bool
  mapper : Option Initializer
  deriving Lean.ToExpr, Repr

inductive Observation where
  | same (name : String) (v : Scalar)
  | length (name : String) (v : Scalar)
  | proto (target : String) (expected : Reference)
  | array (name : String)
  | builtin (method : Method)
  deriving Lean.ToExpr, Repr

inductive Statement where
  | assign (fresh : Bool) (name : String) (value : Initializer)
  | write (target : Reference) (k : Key) (value : Initializer)
  | define (target : Reference) (k : Key) (desc : Initializer)
  | revoke (id : String)
  | invoke (fresh : Bool) (name : String) (call : Call)
  | throws (fault : Fault) (call : Call)
  | assertValue (assertion : Observation)
  deriving Lean.ToExpr, Repr

def Statement.createsRealm : Statement → Bool
  | .assign true _ (.foreign _) => true
  | _ => false

def Statement.runs : Statement → Bool
  | .invoke .. | .throws .. => true
  | _ => false

def Statement.tests : Statement → Bool
  | .assertValue (.builtin _) => false
  | .assertValue _ | .throws .. => true
  | _ => false

def Statement.relevant : Statement → Bool
  | .define .. | .write .. | .revoke _ => true
  | _ => false

def admitted (cross : Bool) (ss : List Statement) : Bool :=
  decide ((ss.filter Statement.createsRealm).length = (if cross then 1 else 0)) &&
    ss.any Statement.runs && ss.any Statement.tests && ss.any Statement.relevant

theorem host_count {cross : Bool} {ss : List Statement} (ok : admitted cross ss = true) :
    (ss.filter Statement.createsRealm).length = if cross then 1 else 0 := by
  rw [admitted,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1.1.1

theorem disjoint {ss : List Statement} (ok : admitted true ss = true) : admitted false ss = false := by
  rw [admitted,host_count ok]
  rfl

end JsProof.Test262.SpeciesScripts
