import LinkedLocation
import LinkedBoundary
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

theorem attached : Attached graph := by
  first
  | exact True.intro
  | exact ⟨rfl,rfl,rfl,_,rfl,rfl,⟨_,rfl⟩,rfl,rfl⟩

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

theorem result : SourceVerified raw ↔ evidence.passed = true :=
  (source_iff binding attached).trans (Linked.result binding checked)

theorem boundary : evidence.passed = true → Public graph :=
  fun passed => Linked.external binding ((source_iff binding attached).mp (result.mpr passed))

theorem callback {m : Mapping} (entry : graph.mapping = some m) :
    ∃ f, lookup program m.target = some f ∧
      ∀ rest, Alias.evaluate ((m.imported,f)::rest) m.aliases m.callback = some f := by
  have a := attached
  unfold Attached at a
  rw [entry] at a
  obtain ⟨_,_,_,f,r⟩ := a
  exact ⟨f,r.lookupTarget,Alias.preserves r.ready f⟩

theorem mapped {m : Mapping} (entry : graph.mapping = some m) (pass : evidence.passed = true) :
    ∃ f, DenseMap.Resolved program m f ∧ DenseMap.Correct program m f ∧
      ∀ x : Value, x.kind = m.kind → Admits f [x] :=
  mapBoundary binding (result.mpr pass) entry

theorem singleton {m : Mapping} {v : Violation}
    (entry : graph.mapping = some m) (root : v.caller = m.name) (bad : evidence = .violation v) :
    BadElement program m v := by
  have proof := checked
  rw [bad] at proof
  exact badElement attached entry root proof

theorem mismatch {m : Mapping} {t : Ticket} {ts : List Ticket} {actual : Completion}
    (entry : graph.mapping = some m) (inventory : evidence = .tickets (t::ts))
    (bad : t.answer = .refuted actual) : BadResult program m t.sample actual := by
  have proof := checked
  rw [inventory] at proof
  exact badResult attached entry proof bad

end CheckedLinked

#print axioms CheckedLinked.binding
#print axioms CheckedLinked.result
#print axioms CheckedLinked.boundary
#print axioms CheckedLinked.callback
#print axioms CheckedLinked.mapped
#print axioms CheckedLinked.singleton
#print axioms CheckedLinked.mismatch

open CheckedLinked in
#eval IO.println ("data " ++ (Linked.diagnosticEcho raw graph evidence).compress)
