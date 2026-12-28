import LinkedSearch
import Lean.Elab.Term

/- The elaborator proposes data. Kernel reduction ties that data to the
raw JS and contract triples and checks either a full inventory or a
concrete call violating the precondition of a resolved declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000

open JsProof JsProof.Linked

namespace CheckedLinked

def raw := include_str "graph.json"

elab "linkedGraph%" : term => do
  match link (← IO.FS.readFile "graph.json") with
  | .ok g => return Lean.toExpr g
  | .error d => throwError d.code

elab "linkedEvidence%" : term => do
  match readEvidence (← IO.FS.readFile "evidence.json") with
  | .ok e => return Lean.toExpr e
  | .error d => throwError d

def graph : Graph := linkedGraph%
def evidence : Evidence := linkedEvidence%

theorem binding : Linked.Bound raw graph := ⟨rfl,(by intro h; cases h),rfl⟩

def program := graph.program
def tickets := match evidence with
  | .tickets ts => ts
  | .violation _ => []

theorem checked : Linked.Checked graph evidence := by
  first
  | refine ⟨_,_,_,_,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  | change Inventory program program tickets
    repeat' first | apply Inventory.nil | apply Inventory.cons
    all_goals replayTicket program tickets

theorem result : Linked.Verified raw ↔ evidence.passed = true :=
  Linked.result binding checked

theorem boundary : evidence.passed = true → Public graph :=
  fun passed => Linked.external binding (result.mpr passed)

end CheckedLinked

#print axioms CheckedLinked.binding
#print axioms CheckedLinked.result
#print axioms CheckedLinked.boundary

open CheckedLinked in
#eval IO.println ("data " ++ (Linked.echo raw graph evidence).compress)
