import PackageSearch
import Lean.Elab.Term

/- A successful elaboration of a proposal supplies data only. Replay
recomputes the graph from exact bytes and checks every proof obligation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

open JsProof JsProof.Package
open JsProof.Linked (Evidence readEvidence)

namespace CheckedPackage

def raw := include_str "graph.json"

elab "packageImage%" : term => do
  match Package.link (← IO.FS.readFile "graph.json") with
  | .ok i => return Lean.toExpr i
  | .error d => throwError d.code

elab "packageEvidence%" : term => do
  match readEvidence (← IO.FS.readFile "evidence.json") with
  | .ok e => return Lean.toExpr e
  | .error d => throwError d

def image : Image := packageImage%
def evidence : Evidence := packageEvidence%
def graph := image.graph
def program := graph.program
def tickets := match evidence with
  | .tickets ts => ts
  | .violation _ => []

theorem binding : Package.Bound raw image :=
  ⟨rfl,(by intro h; cases h),rfl,rfl,rfl,rfl,rfl⟩

theorem exactNames : Exact image := rfl

theorem checked : Linked.Checked graph evidence := by
  first
  | refine ⟨_,_,_,_,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  | change Inventory program program tickets
    repeat' first | apply Inventory.nil | apply Inventory.cons
    all_goals replayTicket program tickets

theorem result : Package.Verified raw ↔ evidence.passed = true :=
  Package.result binding checked

theorem coverage (ok : evidence.passed = true) :
    ∀ u ∈ image.units, Loaded image.routes image.units u.body.file ∧
      ∀ f ∈ u.body.declarations, ∃ g,
        lookup program (Linked.qualify u.body.file f.name) = some g ∧ Valid program g :=
  fun u h => ⟨loaded binding u h,Package.complete binding (result.mpr ok) u h⟩

theorem boundary (ok : evidence.passed = true) :
    ∀ a ∈ image.api, ContractAt program a.target :=
  publicAPI binding (result.mpr ok)

theorem allRoutes (ok : evidence.passed = true) :
    ∀ r ∈ image.routes, ∃ a ∈ image.api, a.subpath = r.1 ∧ a.file = r.2 ∧
      ContractAt program a.target :=
  eachRoute binding (result.mpr ok)

theorem dispatch : ∀ a ∈ image.api, Package.dispatch image a.subpath a.name = some a.target :=
  publicName exactNames

theorem client (ok : evidence.passed = true) (rs : List Request)
    (h : ∀ r ∈ rs, Ready image r) : ∃ observations, Session image rs observations :=
  sessions binding (result.mpr ok) rs h

theorem uniqueObservations (one : Session image rs xs) (two : Session image rs ys) : xs = ys :=
  sessionsUnique one two

end CheckedPackage

#print axioms CheckedPackage.binding
#print axioms CheckedPackage.exactNames
#print axioms CheckedPackage.result
#print axioms CheckedPackage.coverage
#print axioms CheckedPackage.boundary
#print axioms CheckedPackage.allRoutes
#print axioms CheckedPackage.dispatch
#print axioms CheckedPackage.client
#print axioms CheckedPackage.uniqueObservations

open CheckedPackage in
#eval IO.println ("data " ++ (Package.echo raw image evidence).compress)
