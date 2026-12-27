import Test262ModuleAsyncSyntax
import ObjectAssignPlan

/-!
Module instantiation and asynchronous evaluation in a single realm.
One fresh promise carries the module capability. A second, independent
channel records $DONE calls. The heap distinguishes thenable jobs from
non-callable then properties and the native PromiseResolve fast path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

open Objects

-- One invocation in the restricted promise-replacement loop.
structure Update where
  value : Nat
  result : Bool
  deriving Repr, Lean.ToExpr

inductive Reaction where
  | callThen (target : Nat) (method : Method)
  | multiply (child factor : Nat)
  | push (child : Nat) (value : Datum)
  | compare (child : Nat) (expected : List Datum)
  | notify (child : Nat)
  | replace (child : Nat) (variableName : String) (edits : List Update)
  | wake (id : Nat)
  | moduleDone
  deriving Repr

abbrev Job := Async.Job Reaction
abbrev Engine := Async.State Reaction

structure World where
  engine : Engine
  env : ModuleAwait.Env := []
  declared : List String := []
  heap : List Entity := []
  reports : List Bool := []
  failures : Nat := 0
  assertions : Nat := 0
  reverse : List Job := []
  delivered : List Outcome := []
  log : List Datum := []
  compared : List (List Datum) := []
  deriving Repr

def readInput (s : World) : Input → Option V
  | .name x => ModuleAwait.lookup x s.env
  | .literal v => some (.scalar v)

def bind (s : World) (key : String) (v : V) : Option World := do
  let env ← ModuleAwait.write false key v s.env
  return {s with env}

-- A closure may refer to a module variable after a catch scope has
-- been left. Catch bindings are disjoint from the declared names.
def captured (s : World) : Entity → Bool
  | .callable (.raise (.name x)) | .callable (.reject (.name x))
  | .callable (.fulfill (.name x)) | .getter _ x _ => s.declared.contains x
  | _ => true

def fresh (s : World) (e : Entity) : V × World :=
  (.object s.heap.length,{s with heap := s.heap ++ [e]})

def slot : List Entity → Nat → Option Entity
  | [],_ => none
  | e :: _,0 => some e
  | _ :: rest,n+1 => slot rest n

theorem slot_append (h : List Entity) (e : Entity) : slot (h ++ [e]) h.length = some e := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

def entity (s : World) : V → Option Entity
  | .object i => slot s.heap i
  | _ => none

theorem allocated (s : World) (e : Entity) :
    entity (fresh s e).2 (fresh s e).1 = some e := slot_append _ _

def natural : V → Option Nat
  | .scalar (.number x) => do
    let .natural n := ArraySearch.truncate x | none
    guard (n < 2^53 && decide (x = .ofNat n))
    return n
  | _ => none

def exactNumber (n : Nat) : Option V := do
  guard (n < 2^53)
  return .scalar (.number (.ofNat n))

def edit (s : World) (x : String) : Edit → Option World
  | .put v => bind s x (.scalar v)
  | .increment n => do
    let v ← ModuleAwait.lookup x s.env
    bind s x (← exactNumber ((← natural v) + n))

def hoist : World → List (String × Datum) → World
  | s,[] => s
  | s,(x,v) :: xs =>
    let (f,t) := fresh s (.function v)
    hoist {t with env := ⟨x,.factory,some f⟩ :: t.env} xs

def initial (names : Names) : World :=
  let s : Engine := {}
  let start := s.alloc.put 0 (.pending [.moduleDone])
  let bindings := names.vars.map fun x => ModuleAwait.Cell.mk x .variable (some undef)
  hoist { engine := start, env := bindings, declared := names.declared } names.functions

theorem initial_subscription :
    let s : Engine := {}
    s.alloc.subscribe 0 .moduleDone = some (s.alloc.put 0 (.pending [.moduleDone])) :=
  rfl

theorem hoist_engine (s : World) (fs) : (hoist s fs).engine = s.engine := by
  induction fs generalizing s with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨x,v⟩ := pair
    simp only [hoist,fresh]
    exact ih _

theorem initial_capability (n) : (initial n).engine.lookup 0 = some (.pending [.moduleDone]) := by
  unfold initial
  rw [hoist_engine]
  rfl

-- A pending promise's subscriber list is the sole source of reactions
-- at settlement. In particular the monitor never fabricates a delivery.
def settle (s : World) (id : Nat) (r : Outcome) : Option World := do
  let engine ← s.engine.settle id r
  return {s with engine}

def listen (s : World) (id : Nat) (k : Reaction) : Option World := do
  let engine ← s.engine.subscribe id k
  return {s with engine}

def alloc (s : World) : World := {s with engine := s.engine.alloc}

def started (s : World) (r : Outcome) : Option (Nat × World) := do
  let t ← settle (alloc s) s.engine.fresh r
  return (s.engine.fresh,t)

def scheduleThen (s : World) (v : V) (m : Method) : Nat × World :=
  let id := s.engine.fresh
  let p := s.engine.alloc
  (id,{s with engine := {p with queue := p.queue ++ [(.callThen id m,.fulfilled v)]}})

-- The pristine realm admits neither a custom native promise constructor
-- nor a user-defined getter for the name "then". Lookup is synchronous.
def resolve (s : World) (v : V) : Option (Nat × World) :=
  match v with
  | .promise id => some (id,s)
  | _ => match entity s v with
    | some (.callable m) => some (scheduleThen s v m)
    | _ => started s (.fulfilled v)

def chain (s : World) (parent factor : Nat) : Option (Nat × World) := do
  let child := s.engine.fresh
  let t ← listen (alloc s) parent (.multiply child factor)
  return (child,t)

def checked (s : World) (passed : Bool) : World :=
  {s with assertions := s.assertions+1, failures := if passed then s.failures else s.failures+1}

def report (s : World) (error : Bool) := {s with reports := error :: s.reports}

theorem native (s id) : resolve s (.promise id) = some (id,s) := rfl

theorem then_job {s v m} (found : entity s v = some (.callable m)) :
    ∃ id t, resolve s v = some (id,t) ∧ t.engine.lookup id = some (.pending []) ∧
      t.engine.queue = s.engine.queue ++ [(.callThen id m,.fulfilled v)] := by
  cases v with
  | object i =>
    refine ⟨s.engine.fresh,(scheduleThen s (.object i) m).2,?_,s.engine.allocated,rfl⟩
    unfold resolve
    rw [found]
    rfl
  | _ => contradiction

end JsProof.Test262.ModuleAsync
