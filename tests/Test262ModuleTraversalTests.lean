import Test262ModuleTraversalRun
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.ModuleTraversal.Control
open ModuleAncestors (Names)
open Values

def pauseHere : List Datum := [.number (.ofNat 0)]
def ring : Code :=
  [("main",⟨["cycle","observer"],[]⟩),("cycle",⟨["leaf"],pauseHere⟩),
   ("leaf",⟨["cycle"],pauseHere⟩),("observer",⟨["leaf"],[]⟩)]
def diamond : Code :=
  [("main",⟨["left","right","later"],[]⟩),("left",⟨["base"],[]⟩),("right",⟨["base"],[]⟩),
    ("later",⟨["left"],[]⟩),("base",⟨[],pauseHere⟩)]
def traceOf (db : Code) : Option Trace := (run db "main").map (·.last.trace)

-- The same graph with just the external waiting edge redirected to the
-- individual leaf. Keep its internal wait and async ranks unchanged.
def shortCircuit : Option Trace := do
  let p ← visit ring (visitBudget ring) {} [.visit "main"]
  let edges := p.edges.map fun e => if e.2 = "observer" then ("leaf","observer") else e
  let q := {p with edges}
  let w ← launch ring (first q) q.initial
  let t ← drain ring (q.graph ring) (jobBudget ring) w
  return t.trace

def concurrent : Code := [("main",⟨["a","b"],[]⟩),("a",⟨[],pauseHere ++ pauseHere⟩),
  ("b",⟨[],pauseHere⟩)]
def empty : ModuleAncestors.State := {pending := fun _ => 0}
def missingCap : Promises := ({} : Promises).alloc

def scramble : ModuleAncestors.Graph :=
  {order := ["left","right","later","main"],hasAwait := fun _ => false
   parents := fun x => match x with
     | "base" => ["left","right"]
     | "left" => ["later","main"]
     | "later" | "right" => ["main"]
     | _ => []}
def degrees : ModuleAncestors.State := {pending := fun n => if n = "main" then 3 else 1}
def notices := do
  let s ← ModuleAncestors.collect scramble 10 degrees ["left","right"]
  return (s.ready,ModuleAncestors.sequence scramble s)

def finalOrder : Trace :=
  [("leaf",0),("leaf",1),("cycle",0),("cycle",1),("observer",0),("main",0)]

theorem waits_for_component : traceOf ring = some finalOrder := by kernel_rfl

theorem all_runs {r} (ok : Runs ring "main" r) : r.last.trace = finalOrder := by
  have checked := waits_for_component
  unfold traceOf at checked
  cases computed : run ring "main" with
  | none => rw [computed] at checked; contradiction
  | some v =>
    rw [computed] at checked
    cases ok.unique (ran computed)
    exact Option.some.inj checked

theorem impatient : shortCircuit = some
    [("leaf",0),("leaf",1),("cycle",0),("observer",0),("cycle",1),("main",0)] := by kernel_rfl

theorem cannot_be_impatient {r} (ok : Runs ring "main" r) : some r.last.trace ≠ shortCircuit := by
  rw [all_runs ok,impatient]
  decide

theorem shared_once : traceOf diamond = some
    [("base",0),("base",1),("left",0),("right",0),("later",0),("main",0)] := by kernel_rfl

theorem gather_then_order : notices = some
    (["left","later","right","main"],["left","right","later","main"]) := by kernel_rfl

theorem siblings : traceOf concurrent = some
    [("a",0),("b",0),("a",1),("b",1),("a",2),("main",0)] := by kernel_rfl

theorem missing : traceOf [("main",⟨["missing"],[]⟩)] = none := by kernel_rfl
theorem unreachable : traceOf [("main",⟨[],[]⟩),("other",⟨[],[]⟩)] = none := by kernel_rfl
theorem duplicate : traceOf [("main",⟨[],[]⟩),("main",⟨[],[]⟩)] = none := by kernel_rfl
theorem extra_notice : (ModuleAncestors.collect scramble 5 empty ["main"]).isNone = true :=
  by kernel_rfl
theorem still_pending : settledThrough missingCap missingCap.fresh = false := by kernel_rfl
theorem repeated : traceOf [("main",⟨["a","a"],[]⟩),("a",⟨[],pauseHere⟩)] =
    some [("a",0),("a",1),("main",0)] := by kernel_rfl

end JsProof.Test262.ModuleTraversal.Control

#print axioms JsProof.Test262.ModuleAncestors.notify_iff
#print axioms JsProof.Test262.ModuleAncestors.gathered
#print axioms JsProof.Test262.ModuleAncestors.Gathers.unique
#print axioms JsProof.Test262.ModuleAncestors.Notifies.decreases
#print axioms JsProof.Test262.ModuleAncestors.Gathers.decreases
#print axioms JsProof.Test262.ModuleAncestors.Notifies.ready
#print axioms JsProof.Test262.ModuleAncestors.Gathers.ready
#print axioms JsProof.Test262.ModuleAncestors.member_iff
#print axioms JsProof.Test262.ModuleAncestors.listed
#print axioms JsProof.Test262.ModuleAncestors.once
#print axioms JsProof.Test262.ModuleAncestors.Gathers.selected

#print axioms JsProof.Test262.ModuleTraversal.inside
#print axioms JsProof.Test262.ModuleTraversal.outside
#print axioms JsProof.Test262.ModuleTraversal.external_wait
#print axioms JsProof.Test262.ModuleTraversal.revisit
#print axioms JsProof.Test262.ModuleTraversal.visited
#print axioms JsProof.Test262.ModuleTraversal.Visits.unique
#print axioms JsProof.Test262.ModuleTraversal.queued
#print axioms JsProof.Test262.ModuleTraversal.no_restart
#print axioms JsProof.Test262.ModuleTraversal.launched
#print axioms JsProof.Test262.ModuleTraversal.woke
#print axioms JsProof.Test262.ModuleTraversal.Wakes.criteria
#print axioms JsProof.Test262.ModuleTraversal.drained
#print axioms JsProof.Test262.ModuleTraversal.unique_iff
#print axioms JsProof.Test262.ModuleTraversal.covered
#print axioms JsProof.Test262.ModuleTraversal.finished_lookup
#print axioms JsProof.Test262.ModuleTraversal.complete
#print axioms JsProof.Test262.ModuleTraversal.ran
#print axioms JsProof.Test262.ModuleTraversal.Runs.executed
#print axioms JsProof.Test262.ModuleTraversal.Launches.unique
#print axioms JsProof.Test262.ModuleTraversal.Drains.unique
#print axioms JsProof.Test262.ModuleTraversal.Runs.unique
#print axioms JsProof.Test262.ModuleTraversal.Control.waits_for_component
#print axioms JsProof.Test262.ModuleTraversal.Control.all_runs
#print axioms JsProof.Test262.ModuleTraversal.Control.impatient
#print axioms JsProof.Test262.ModuleTraversal.Control.cannot_be_impatient
#print axioms JsProof.Test262.ModuleTraversal.Control.shared_once
#print axioms JsProof.Test262.ModuleTraversal.Control.gather_then_order
#print axioms JsProof.Test262.ModuleTraversal.Control.siblings
#print axioms JsProof.Test262.ModuleTraversal.Control.missing
#print axioms JsProof.Test262.ModuleTraversal.Control.unreachable
#print axioms JsProof.Test262.ModuleTraversal.Control.duplicate
#print axioms JsProof.Test262.ModuleTraversal.Control.extra_notice
#print axioms JsProof.Test262.ModuleTraversal.Control.still_pending
#print axioms JsProof.Test262.ModuleTraversal.Control.repeated
