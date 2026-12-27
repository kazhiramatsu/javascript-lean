import Test262DefaultsParse
import Test262DefaultsEnvironment
import Test262GlobalNames
import ObjectRules

/-!
A single fresh activation with an expression in its formal parameter list.
The probes are ordinary zero-argument function expressions returning a
reference. Their destinations must be declared in the outer Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

abbrev Tokens := Defaults.Tokens
abbrev Reader (α : Type) := Defaults.Reader α
abbrev lexAll := Defaults.lexAll

inductive Member where
  | method (name : String) (generator : Bool)
  | setter (name : String)
  deriving Repr, Lean.ToExpr

def Member.name : Member → String
  | .method x _ | .setter x => x

def Member.deferred : Member → Bool
  | .method _ gen => gen
  | .setter _ => false

def Member.sets : Member → Bool
  | .method .. => false
  | .setter _ => true

inductive Target where
  | arrow
  | expression (generator : Bool)
  | declared (name : String) (generator : Bool)
  | object (member : Member)
  | classMember (owner : String) (assigned isStatic : Bool) (member : Member)
  deriving Repr, Lean.ToExpr

def Target.names : Target → List String
  | .declared x _ | .classMember x .. => [x]
  | _ => []

def Target.member : Target → Option Member
  | .object m | .classMember _ _ _ m => some m
  | _ => none

def Target.deferred : Target → Bool
  | .arrow => false
  | .expression g | .declared _ g => g
  | .object m | .classMember _ _ _ m => m.deferred

def Target.setter (t : Target) : Bool := t.member.any Member.sets

def Target.instancePath : Target → Bool
  | .classMember _ _ false _ => true
  | _ => false

def Target.enumerable : Target → Bool
  | .object _ => true
  | _ => false

structure Capture where
  destination : String
  reference : String
  deriving Repr, Lean.ToExpr

inductive Initial where
  | literal (v : Datum)
  | probe (capture : Capture)
  deriving Repr, Lean.ToExpr

structure Check where
  name : String
  invoke : Bool
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  outer : String
  before : Option Datum
  after : Option Datum
  probes : List String
  target : Target
  formal : String
  initial : Initial
  localName : String
  localValue : Datum
  bodyProbe : Capture
  later : Option Datum
  supplied : Option Datum
  resume : Bool
  checks : List Check
  deriving Repr, Lean.ToExpr

def Program.bindings (p : Program) : List String :=
  p.outer :: p.probes ++ p.target.names

def Program.privateName (p : Program) (x : String) : Bool :=
  !Defaults.Read.present x (p.probes ++ p.target.names)

def Program.saves (p : Program) : Bool :=
  Defaults.Read.present p.bodyProbe.destination p.probes &&
  match p.initial with
  | .literal _ => true
  | .probe c => Defaults.Read.present c.destination p.probes

def Program.wellScoped (p : Program) : Bool :=
  Defaults.Read.unique p.bindings && p.privateName p.formal &&
  p.privateName p.localName && p.saves

def Program.valid (p : Program) : Bool :=
  p.wellScoped && decide (p.resume = p.target.deferred) &&
  (!p.target.setter || p.supplied.isSome) && p.checks.any Check.invoke

theorem Program.distinct {p : Program} (ok : p.valid = true) :
    p.bindings.Nodup ∧ p.resume = p.target.deferred ∧ p.checks.any Check.invoke = true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have names := ok.1.1.1
  rw [wellScoped,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Defaults.Read.unique_iff] at names
  exact ⟨names.1.1.1,of_decide_eq_true ok.1.1.2,ok.2⟩
end JsProof.Test262.ParameterScope
