import Test262ModuleDeferredJobs
import Test262ModuleSyncReady

/-!
The work list separates discovery from the start of a module body.
Every requested name is loaded before this traversal. A synchronous
parent blocked by an asynchronous child is supported at the entry
point. Interior blocked parents in this fragment must have their own
top-level await. Re-entering a path before it is scheduled fails closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Values

def sync (w : World) : Body → Option World
  | .setup => some {w with events := some []}
  | .append v | .forward _ v | .publish _ _ (some v) => w.push v
  | .publish _ _ none => some w
  | .suspend .. => none

def launch (w : World) (name : String) (children : List String) (b : Body) : Option World := do
  let pending := children.filter fun x => !w.finished.contains x
  if let .suspend first last := b then
    if pending.isEmpty then return ← w.suspend name first last
    return {w with waiting := w.waiting ++ [⟨name,pending,first,last⟩]}
  guard pending.isEmpty
  return (← sync w b).finish name

inductive Task where
  | visit (name : String) (stack : List String)
  | run (name : String) (children : List String) (body : Body)
  deriving Repr

def visits (names stack : List String) : List Task := names.map fun x => .visit x stack

def expand (p : Program) (w : World) (task : Task) : Option (World × List Task) := do
  match task with
  | .visit x stack =>
    if stack.contains x then return ← none
    if w.started.contains x then return (w,[])
    let d ← p.find x
    let u := { w with started := x::w.started }
    let cs ← collect p u d.edges []
    return (u, visits cs (x::stack) ++ [.run x cs d.body])
  | .run x cs body => return (← launch w x cs body,[])

def walk (p : Program) : Nat → World → List Task → Option World
  | 0,_,_ => none
  | _+1,w,[] => some w
  | fuel+1,w,task::ts => do
    let (t,next) ← expand p w task
    walk p fuel t (next ++ ts)

inductive Executes (p : Program) : World → List Task → World → Prop where
  | empty : Executes p w [] w
  | step : expand p w task = some (t,next) → Executes p t (next ++ ts) v →
      Executes p w (task::ts) v

theorem executed {p f w tasks v} (ok : walk p f w tasks = some v) : Executes p w tasks v := by
  induction f generalizing w tasks with
  | zero => cases ok
  | succ f ih =>
    cases tasks with
    | nil => cases ok; exact .empty
    | cons task ts =>
      rw [walk] at ok
      obtain ⟨⟨_,_⟩,first,more⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .step first (ih more)

/-- A second visit never repeats the body, including between suspension
    and settlement. It cannot enqueue an extra continuation. -/
theorem shared_visit (p : Program) {x w} (seen : w.started.contains x = true) :
    expand p w (.visit x []) = some (w,[]) := by
  dsimp only [expand]
  rw [seen]
  rfl

def fuel (p : Program) := (p.deps.length+2) * (Modules.loadBudget p.database+2)

/-- The entry's body has not begun when evaluation of the first queue
    finishes. It runs only after all of its dependencies are complete. -/
def initial (p : Program) : Option World := do
  let names ← collect p {} p.root.edges []
  let w ← walk p (fuel p) {} (visits names [])
  drain (2*p.deps.length+1) w

inductive Initial (p : Program) : World → Prop where
  | ready : collect p {} p.root.edges [] = some names →
      Executes p {} (visits names []) w → Drains w v → Initial p v

theorem initialized {p w} (h : initial p = some w) : Initial p w := by
  obtain ⟨_,cs,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨_,run,h⟩ := Objects.Assign.bind_some_iff.mp h
  exact .ready cs (executed run) (drained h)

theorem Initial.idle {p w} (h : Initial p w) : quiet w = true := by
  cases h with | ready _ _ jobs => exact jobs.completed

def inputs (p : Program) (w : World) : ModuleSync.Inputs :=
  ⟨p.database, fun x =>
    if w.finished.contains x then .evaluated true
    else if w.started.contains x || x == p.name then .evaluating
    else .linked ((p.find x).any fun d => d.body.async)⟩

theorem finished_ready {p : Program} {w : World} {x} (done : w.finished.contains x = true) :
    ModuleSync.ready (inputs p w) x = some true := by
  apply ModuleSync.reuse
  dsimp only [inputs]
  rw [done]
  rfl

def activate (p : Program) (w : World) (x : String) : Option World := do
  let .true ← ModuleSync.ready (inputs p w) x | none
  let t ← walk p (fuel p) w [.visit x []]
  guard (quiet t && t.finished.contains x)
  return t

theorem activated {p w name t} (ok : activate p w name = some t) :
    Executes p w [.visit name []] t ∧ quiet t = true ∧ t.finished.contains name = true := by
  obtain ⟨answer,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases answer
  · cases ok
  obtain ⟨v,run,h⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,g,h⟩ := Objects.Assign.bind_some_iff.mp h
  cases h
  have both : quiet t && t.finished.contains name := by
    cases q : quiet t && t.finished.contains name with
    | false => rw [q] at g; cases g
    | true => rfl
  exact ⟨executed run,Bool.and_eq_true_iff.mp both⟩

theorem requested {p w name t} (ok : activate p w name = some t) :
    ModuleSync.Checks (inputs p w) [] [name] true := by
  obtain ⟨answer,safe,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases answer with
  | false => cases ok
  | true => exact ModuleSync.searched safe

end JsProof.Test262.ModuleDeferredGraph
