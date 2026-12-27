import Test262DynamicCycleGraph

/-!
InnerModuleEvaluation performs DFS over supplied ordered requests. Back edges visit a live stack record without executing its body twice. A dependency already outside the stack redirects through its component root. The traversal theorem checks the actual roots, counters, asynchronous parent lists, top-level capability and first pending resumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Objects.Assign (bind_some_iff)

def beginVisit (s : State) (v : Vertex) : State :=
  let c := s.cell v
  let r := {c with status := .active,index := s.nextIndex,low := s.nextIndex}
  {(s.put v r) with nextIndex := s.nextIndex+1,stack := v :: s.stack}

-- Attach a postorder dependency. A vertex still on the stack affects
-- the low-link index. A completed component redirects to its root.
def dependency (s : State) (v child : Vertex) : Option State := do
  let c := s.cell v
  let d := s.cell child
  let (s,dep) ← match d.status with
    | .active =>
      pure (s.put v {c with low := min c.low d.low},child)
    | .waiting | .done => do
      let root ← d.root
      guard (s.cell root).failure.isNone
      pure (s,root)
    | .linked => none
  let parent := s.cell v
  let target := s.cell dep
  if target.order.isSome then
    guard (v ≠ dep)
    let t := s.put v {parent with pending := parent.pending+1}
    pure (t.put dep {target with parents := target.parents ++ [v]})
  else pure s

def close (root : Vertex) : Nat → State → Option State
  | 0,_ => none
  | fuel+1,s => do
    let v :: tail := s.stack | none
    let c := s.cell v
    guard (c.status = .active)
    let status := if c.order.isSome then Status.waiting else Status.done
    let t := {(s.put v {c with root := some root,status}) with stack := tail}
    if v = root then pure t else close root fuel t

def finishVisit (s : State) (v : Vertex) :=
  let c := s.cell v
  if c.index = c.low then close v s.stack.length s else some s

def visit (p : Plan) : Nat → State → Vertex → Option State
  | 0,_,_ => none
  | fuel+1,s,v => do
    let c := s.cell v
    match c.status with
    | .active => pure s
    | .waiting | .done => do guard c.failure.isNone; pure s
    | .linked =>
      let initial := beginVisit s v
      let t ← (p.get v).requests.foldlM (fun prior child => do
        let u ← visit p fuel prior child
        dependency u v child) initial
      finishVisit (← action p v t) v

theorem on_stack {p fuel s v} (h : (State.cell s v).status = .active) :
    visit p (fuel+1) s v = some s := by rw [visit]; dsimp only; rw [h];rfl

theorem redirected {s v w root} (finished : (State.cell s w).status = .waiting)
    (ancestor : (s.cell w).root = some root) (clean : (s.cell root).failure = none)
    (pending : (s.cell root).order.isSome = true) (ne : v ≠ root) :
    dependency s v w =
      some ((s.put v {(s.cell v) with pending := (s.cell v).pending+1}).put root
        {(s.cell root) with parents := (s.cell root).parents ++ [v]}) := by
  unfold dependency
  dsimp only
  rw [finished]
  dsimp only
  rw [ancestor,Option.bind_eq_bind,Option.bind_some]
  refine bind_some_iff.mpr ⟨(),by rw [clean];rfl,?_⟩
  refine bind_some_iff.mpr ⟨(s,root),rfl,?_⟩
  dsimp only
  rw [pending]
  exact bind_some_iff.mpr ⟨(),by unfold guard;rw [ite_eq_left ne];rfl,rfl⟩

def boot : Option State := do
  let e : Tasks := {}
  let t ← e.alloc.subscribe 0 (.caught .entry)
  let u : State := {tasks := t.alloc}
  return u.put .entry {capability := some 1}

def first : Option State := do
  let s ← visit plan 6 (← boot) .entry
  guard s.stack.isEmpty
  return {s with tasks := ← s.tasks.subscribe 1 (.publish 0)}

def discovered : Table Cell :=
  ⟨{status := .waiting,index := 0,low := 0,root := some .entry,order := some 4,
      pending := 2,capability := some 1},
   {status := .waiting,index := 1,low := 1,root := some .b,order := some 2,
      pending := 1,parents := [.entry,.x]},
   {status := .waiting,index := 2,low := 1,root := some .b,order := some 1,
      pending := 1,parents := [.b]},
   {status := .waiting,index := 3,low := 1,root := some .b,order := some 0,parents := [.c]},
   {status := .waiting,index := 4,low := 4,root := some .x,order := some 3,
      pending := 1,parents := [.entry]}⟩

structure Traversed (s : State) : Prop where
  records : s.cells = discovered
  empty : s.stack = []
  count : s.nextIndex = 5 ∧ s.nextOrder = 5
  running : s.started = [.a]
  queue : s.tasks.queue = [(.resume .a 2,zero)]
  waiting : s.tasks.lookup 1 = some (.pending [.publish 0])

theorem traversed : ∃ s, first = some s ∧ Traversed s :=
  ⟨_,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩

end JsProof.Test262.DynamicCycle
