import Test262ModuleDeliverySyntax
import Test262ModuleDeliveryQueue

/-!
Only the side-effect import is a static edge of the entry. Link the
dynamic target separately and reuse the world populated by setup.
Gather, execute and drain its asynchronous dependencies first. Project
a native promise join for zero or one asynchronous frontier module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleDelivery
open ModuleDeferredGraph
open Values (Datum)

def Program.graph (p : Program) : ModuleDeferredGraph.Program :=
  ⟨p.name,⟨[.eager p.entry.setup],[],false⟩,p.deps⟩

def permitted (setup root : String) (pair : String × Dependency) : Bool :=
  if pair.1 = setup then pair.2.edges.isEmpty && decide (pair.2.body = .setup)
  else (match pair.2.body with | .append .. | .suspend .. => true | _ => false) &&
    pair.2.edges.all fun e => match e with
    | .eager x => x != root && x != setup
    | _ => false

def Program.closed (p : Program) :=
  p.graph.interface && p.entry.setup != p.entry.target && p.name != p.entry.target &&
  p.deps.all (permitted p.entry.setup p.name) &&
  match Modules.load p.graph.database (Modules.loadBudget p.graph.database+1) []
      [p.name,p.entry.target] with
  | some (.ready seen) => seen.length == p.deps.length+1
  | _ => false

structure Visit where
  initial : World
  list : List String
  launched : World
  complete : World
  deriving Repr

def prepare (p : Program) : Option Visit := do
  let s ← initial p.graph
  let xs ← gather p.graph s (Modules.loadBudget p.graph.database) [] [p.entry.target]
  let t ← walk p.graph (fuel p.graph) s (visits xs [])
  let w ← drain (2*p.deps.length+1) t
  return ⟨s,xs,t,w⟩

structure Prepared (p : Program) (v : Visit) : Prop where
  start : Initial p.graph v.initial
  gathered : Gathers p.graph v.initial [] [p.entry.target] v.list
  run : Executes p.graph v.initial (visits v.list []) v.launched
  drained : Drains v.launched v.complete

theorem prepared {p v} (ok : prepare p = some v) : Prepared p v := by
  obtain ⟨_,first,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,found,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,launched,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,done,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨initialized first,gathered found,executed launched,drained done⟩

def Program.handler (p : Program) (w : World) : Context :=
  ⟨w,[(p.entry.binding,p.entry.target)]⟩

def Program.action (p : Program) (w : World) :=
  read p.graph (p.handler w) p.entry.binding p.entry.key

def Program.checks (p : Program) (v : Visit) (t : Context) : Bool :=
  decide (v.list.length ≤ 1) && decide (p.entry.count.getD 0 = 0) &&
  decide (owner p.graph (p.handler v.complete) p.entry.binding = some p.entry.target) &&
  decide (ModuleDeferred.mapped (.name p.entry.key) = some p.entry.key) &&
  decide (v.complete.events = some p.entry.before) &&
  decide (t.world.events = some p.entry.after)

structure Observed (p : Program) (v : Visit) (t : Context) : Prop where
  bound : v.list.length ≤ 1
  count : p.entry.count.getD 0 = 0
  chained : Queue.run p.entry.count.isSome (!v.list.isEmpty) = some (0,false)
  noThen : read p.graph (p.handler v.complete) p.entry.binding "then" =
    some (p.handler v.complete,.scalar .undef)
  before : v.complete.events = some p.entry.before
  ready : ModuleSync.Checks (inputs p.graph v.complete) [] [p.entry.target] true
  triggered : Executes p.graph v.complete [.visit p.entry.target []] t.world
  settled : quiet t.world = true ∧ t.world.finished.contains p.entry.target = true
  after : t.world.events = some p.entry.after

theorem observed {p : Program} {v : Visit} {t value}
    (a : p.action v.complete = some (t,value)) (ok : p.checks v t = true) :
    Observed p v t := by
  simp only [Program.checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨n,c⟩,x⟩,m⟩,b⟩,d⟩ := ok
  obtain ⟨name,h,r,e,s⟩ := demand m a
  rw [x] at h
  cases h
  exact ⟨n,c,Queue.quiet _ _,then_unchanged x,b,r,e,s,d⟩

end JsProof.Test262.ModuleDelivery
