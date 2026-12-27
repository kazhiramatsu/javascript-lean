import Test262ModuleTreeWorld

/-!
Execution capabilities are distinct from the promises stored in export
cells. Awaiting a settled promise appends a resumption to the queue and
marks the promise as handled. Awaiting a native promise preserves its
identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (V Outcome normal)
open Objects

def listen (w : World) (id : Nat) (task : Reaction) : Option World := do
  let state ← w.engine.subscribe id task
  return {w with engine := state}

def settle (s : World) (id : Nat) (r : Outcome) : Option World := do
  let state ← s.engine.settle id r
  return {s with engine := state}

def allocate (w : World) : World := {w with engine := w.engine.alloc}

def immediate (w : World) (r : Outcome) : Option (Nat × World) := do
  let t ← settle (allocate w) w.engine.fresh r
  return (w.engine.fresh,t)

def subscribe (s : World) (parent : Nat) (cont : Nat → Reaction) : Option (Nat × World) := do
  let t ← listen (allocate s) parent (cont s.engine.fresh)
  return (s.engine.fresh,t)

def operand (db : Modules.Table) (src : Source) (s : World) : Input → Option (V × World)
  | .value v => some (.scalar v,s)
  | .resolved v => do
    let (id,t) ← immediate s (.fulfilled (.scalar v))
    return (.promise id,t)
  | .rejected r => do
    let (id,t) ← immediate s (.rejected (.scalar r))
    return (.promise id,t)
  | .variable x => do return (← fetch db src s x,s)

def resolve (s : World) : V → Option (Nat × World)
  | .promise id => some (id,s)
  | .scalar v => immediate s (.fulfilled (.scalar v))
  | _ => none

def pause (s : World) (f : Frame) (v : V) (k : Write) : Option World := do
  let (id,t) ← resolve s v
  let u ← listen t id (.resume f k)
  return log u (.pause f.owner.name id)

def capability (s : World) (src : Source) : Option (Option Nat × World) := do
  if !src.hasTLA then return (none,s)
  let i := s.engine.fresh
  let t ← listen (allocate s) i (.fulfilled src.name)
  return (some i,t)

def change (s : World) (src : Source) (x : String) (v : Datum) : Option World := do
  guard (src.mutable x)
  let (parent,t) ← immediate s normal
  let (_,u) ← subscribe t parent (.change ⟨src.name,x⟩ v)
  return u

def later (db : Modules.Table) (s : World) (src : Source) (x : String) (v : Datum) : Option World := do
  let ref ← src.locate db x
  let (parent,t) ← immediate s normal
  let (child,u) ← subscribe t parent (.later ref v)
  let (_,w) ← subscribe u child .report
  return w

def write (s : World) (src : Source) : Write → Outcome → Option World
  | .ignore,.fulfilled _ => some s
  | .initialize x,.fulfilled v => initializeSlot s ⟨src.name,x⟩ v
  | .assertion expected,.fulfilled v => some (checkValue s (v.same (.scalar expected)))
  | .caught _,.fulfilled _ => some s
  | .caught x,.rejected r => do
    guard (src.mutable x)
    assign s ⟨src.name,x⟩ r
  | _,_ => none

-- A sync module has no execution capability even if one of the
-- modules it imports contains a top-level await.
theorem sync {src : Source} (s : World) (h : src.hasTLA = false) :
    capability s src = some (none,s) := by
  unfold capability
  rw [h]
  rfl

theorem asynchronous {src : Source} (s : World) (h : src.hasTLA = true) :
    ∃ t, capability s src = some (some s.engine.fresh,t) ∧
      t.engine.lookup s.engine.fresh = some (.pending [.fulfilled src.name]) ∧
      t.engine.queue = s.engine.queue := by
  unfold capability
  rw [h]
  let id := s.engine.fresh
  let t := {s with engine := s.engine.alloc.put id (.pending [.fulfilled src.name])}
  refine ⟨t,?_,Async.State.put_here ..,rfl⟩
  have creation : listen (allocate s) id (.fulfilled src.name) = some t := by
    have ready : (allocate s).engine.lookup id = some (.pending []) := s.engine.allocated
    unfold listen
    rw [Async.State.subscribe_pending ready]
    rfl
  change (listen (allocate s) id (.fulfilled src.name) >>= fun u => some (some id,u)) = _
  rw [creation]
  rfl

theorem resume_queued {s : World} {id : Nat} {r : Outcome}
    (settled : s.engine.lookup id = some (.settled r)) (f : Frame) (k : Write) :
    ∃ t, pause s f (.promise id) k = some t ∧
      t.engine.queue = s.engine.queue ++ [(.resume f k,r)] ∧
      t.engine.unhandled = s.engine.unhandled.erase id := by
  let e := {s.engine with
    queue := s.engine.queue ++ [(Reaction.resume f k,r)]
    unhandled := s.engine.unhandled.erase id}
  let t := {s with engine := e}
  refine ⟨log t (.pause f.owner.name id),?_,rfl,rfl⟩
  change (listen s id (.resume f k) >>= fun u => some (log u (.pause f.owner.name id))) = _
  unfold listen
  rw [Async.State.subscribe_settled settled]
  rfl

end JsProof.Test262.ModuleTree
