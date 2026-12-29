import Test262ModuleSyncSyntax
import Test262ModuleDeferredJobs

/-!
The root either reads its own deferred namespace, executes a synchronous
dependency, demands that dependency for the first time, or waits for
one asynchronous dependency. No other body may schedule a reaction.
The access being checked can traverse several as-yet unexecuted bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSync
open Values
open ModuleDeferredGraph (Edge)

def record (es : List Edge) := Modules.record (es.flatMap Edge.items)

def Program.db (p : Program) : Modules.Table :=
  (p.name,.valid (record [p.root.edge])) ::
    p.children.map fun (name,c) => (name,.valid (record c.edges))

def Program.loaded (p : Program) :=
  Modules.load p.db (Modules.loadBudget p.db) [] [p.name]

inductive Route where
  | self
  | eager
  | demand
  | continuation
  deriving Repr, DecidableEq

structure Event where
  route : Route
  executing : String
  target : String
  deriving Repr, DecidableEq

def singleReader (p : Program) (x : String) :=
  p.children.all fun (name,d) =>
    match d with
    | .read .. => name == x
    | _ => true

/-- One syntactically matched catch writes the exception to the fresh
    slot read by the root. In the snapshot form the false flag is
    installed just before the read and copied immediately afterwards. -/
def event (p : Program) : Option Event := do
  let x := p.root.edge.request.name
  match p.root.observation with
  | .localThrow =>
    guard (x == p.name && p.children.isEmpty)
    return ⟨.self,x,x⟩
  | .caught slot before after snapshot =>
    let .read _ q ← p.children.lookup x | none
    guard (singleReader p x && x != p.name && slot == q.slot && snapshot == q.snapshot)
    match p.root.edge with
    | .eager _ =>
      guard (!before && !after && !q.suspended)
      return ⟨.eager,x,q.target⟩
    | .deferred .. =>
      guard (q.target == x && p.children.length == 1)
      if q.suspended then
        guard (!before && after)
        return ⟨.continuation,x,x⟩
      guard (before && !after)
      return ⟨.demand,x,x⟩
    | _ => none

def Event.async (e : Event) := e.route == .continuation

def outside (p : Program) (e : Event) : Inputs :=
  ⟨p.db, fun x =>
    if x == p.name || x == e.executing then
      if e.async then .asynchronous else .evaluating
    else .linked false⟩

def linked (p : Program) : Inputs :=
  ⟨p.db, fun x => if x == p.name then .evaluating else .linked false⟩

def after (p : Program) (e : Event) : Inputs :=
  ⟨p.db, fun x => if x == e.executing then .evaluated true else (linked p).phase x⟩

open ModuleDeferredGraph (Promises Reaction start awaited ended)

/-- Start the asynchronous body. Only a resumption job may execute
    the try statement after the await. A module completion reaction
    then releases the importing module for its final read. -/
def resume (x : String) : Option Promises := do
  let s ← start {} x .undef
  let [(.resume name id .undef,result)] := s.queue | none
  guard (name == x && id == 0 && decide (result = awaited))
  return {s with queue := []}

def completes (x : String) (s : Promises) : Bool := Id.run do
  let some u := s.settle 0 ended | return false
  let [(.complete name,result)] := u.queue | return false
  return name == x && decide (result = ended) && u.unhandled.isEmpty

def enter (p : Program) (e : Event) : Option Promises :=
  match e.route with
  | .self | .eager => some {}
  | .demand => do
    let .true ← ready (linked p) e.executing | none
    return {}
  | .continuation => resume e.executing

def leave (p : Program) (e : Event) (s : Promises) : Bool :=
  if e.async then
    completes e.executing s && decide (ready (after p e) e.executing = some true)
  else s.queue.isEmpty

inductive Between (p : Program) (e : Event) (s : Promises) : Prop where
  | self : e.route = .self → s = {} → Between p e s
  | eager : e.route = .eager → s = {} → Between p e s
  | forced : e.route = .demand → Checks (linked p) [] [e.executing] true → s = {} → Between p e s
  | resumed : e.route = .continuation → resume e.executing = some s →
      completes e.executing s = true → Checks (after p e) [] [e.executing] true → Between p e s

theorem placed {p e s} (a : enter p e = some s) (b : leave p e s = true) : Between p e s := by
  unfold enter at a
  cases r : e.route with
  | self => rw [r] at a; cases a; exact .self r rfl
  | eager => rw [r] at a; cases a; exact .eager r rfl
  | demand =>
    rw [r] at a
    obtain ⟨answer,h,a⟩ := Objects.Assign.bind_some_iff.mp a
    cases answer with
    | false => cases a
    | true => cases a; exact .forced r (searched h) rfl
  | continuation =>
    rw [r] at a
    have t : e.async = true := by unfold Event.async; rw [r]; rfl
    unfold leave at b
    rw [ite_eq_left t] at b
    obtain ⟨finish,ok⟩ := Bool.and_eq_true_iff.mp b
    exact .resumed r a finish (searched (of_decide_eq_true ok))

end JsProof.Test262.ModuleSync
