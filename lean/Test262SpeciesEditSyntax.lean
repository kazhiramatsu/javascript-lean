import Test262SpeciesEditLaws

/-! The shared species statement reader supplies object construction,
assignments, getter installation, host calls and simple observations.
Only the method calls in this extension can satisfy the invocation
requirement. The host is either absent or called exactly once. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

abbrev Tokens := SpeciesScripts.Tokens
abbrev Reader := SpeciesScripts.Reader
abbrev Initializer := SpeciesScripts.Initializer
abbrev Reference := SpeciesScripts.Reference
abbrev Fault := SpeciesScripts.Fault
abbrev lexAll := AccessorScan.lexAll

structure Call where
  method : Method
  receiver : Reference
  borrowed : Bool
  arguments : List Initializer
  deriving Lean.ToExpr, Repr

inductive Statement where
  | common (s : SpeciesScripts.Statement)
  | invoke (fresh : Bool) (id : String) (call : Call)
  | throws (kind : Fault) (call : Call)
  | index (id : String) (n : Nat) (value : SpeciesScripts.Scalar)
  deriving Lean.ToExpr, Repr

def Statement.host : Statement → Bool
  | .common s => s.createsRealm
  | _ => false

def Statement.relevant : Statement → Bool
  | .common s => s.relevant
  | _ => false

def Statement.runs : Statement → Bool
  | .invoke .. | .throws .. => true
  | _ => false

def Statement.observes : Statement → Bool
  | .common (.assertValue _) | .throws .. | .index .. => true
  | _ => false

def Statement.supported : Statement → Bool
  | .common (.invoke ..) | .common (.throws ..) => false
  | _ => true

def admitted (cross : Bool) (ss : List Statement) : Bool :=
  decide ((ss.filter Statement.host).length = (if cross then 1 else 0)) &&
    ss.all Statement.supported && ss.any Statement.runs &&
    ss.any Statement.observes && ss.any Statement.relevant

theorem host_count {cross : Bool} {ss : List Statement} (ok : admitted cross ss = true) :
    (ss.filter Statement.host).length = if cross then 1 else 0 := by
  rw [admitted,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1.1.1.1

theorem disjoint {ss : List Statement} (ok : admitted true ss = true) :
    admitted false ss = false := by
  rw [admitted,host_count ok]
  rfl

end JsProof.Test262.SpeciesEdits
