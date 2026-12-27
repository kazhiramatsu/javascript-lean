import Test262ModuleTreeJobs

/-!
Run the initial segment of each direct dependency before taking any
reaction. A child that reaches an await suspends without preventing the
next sibling from starting. The root remains blocked until every child
has finished. A back edge to the root introduces no second invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (V Outcome normal)
open Objects

structure Context where
  db : Modules.Table
  root : Source
  deriving Repr

-- Only the root has a top-level capability. For a child, completion
-- releases one of the root's pending dependencies.
def finish (ctx : Context) (s : World) (x : String) : Option World := do
  guard (s.started.contains x && !(s.finished.contains x))
  let t := log {s with finished := x :: s.finished} (.finish x)
  if x == ctx.root.name then return ← settle t 0 normal
  guard (s.pending.contains x)
  return {t with pending := s.pending.erase x}

def exit (ctx : Context) (s : World) (src : Source) (cap : Option Nat) : Option World :=
  let t := log s (.exit src.name)
  match cap with
  | some id => settle t id normal
  | none => finish ctx t src.name

inductive Next where
  | step (s : World)
  | paused (s : World)
  deriving Repr

def publish (ctx : Context) (s : World) (f : Frame) (name : String)
    (waits : Bool) (rhs : Input) : Option Next := do
  let (v,t) ← operand ctx.db f.owner s rhs
  if waits then return .paused (← pause t f v (.initialize name))
  return .step (← initializeSlot t ⟨f.owner.name,name⟩ v)

def applyInstr (ctx : Context) (s : World) (f : Frame) : Instr → Option Next
  | .declare _ none | .unreachable _ => some (.step s)
  | .declare x (some v) => do return .step (← assign s ⟨f.owner.name,x⟩ (.scalar v))
  | .publish x waits rhs => publish ctx s f x waits rhs
  | .global x v => some (.step (globalWrite s x v))
  | .capture x => do return .step (← snapshot s f.owner.name x)
  | .suspend rhs => do
    let (v,t) ← operand ctx.db f.owner s rhs
    return .paused (← pause t f v .ignore)
  | .expect q => do return .step (checkValue s (← query ctx.db f.owner s q))
  | .awaited x expected => do
    let v ← fetch ctx.db f.owner s x
    return .paused (← pause s f v (.assertion expected))
  | .handle x target => do
    let v ← fetch ctx.db f.owner s x
    return .paused (← pause s f v (.caught target))
  | .change x v => do return .step (← change s f.owner x v)
  | .later x v => do
    guard (f.owner.name == ctx.root.name)
    return .step (← later ctx.db s f.owner x v)
  | .done => do
    guard (f.owner.name == ctx.root.name)
    return .step (report s false)

-- Complete one synchronous segment. A suspension stores exactly the
-- unexecuted suffix in its resumption, leaving the job queue untouched
-- until the current traversal is done.
def segment (ctx : Context) (src : Source) (cap : Option Nat) :
    List Instr → World → Option World
  | [],s => if s.failed then some s else exit ctx s src cap
  | cmd :: rest,s => do
    if s.failed then return s
    match ← applyInstr ctx s ⟨src,cap,rest⟩ cmd with
    | .paused t => return t
    | .step t => segment ctx src cap rest t

def start (ctx : Context) (s : World) (src : Source) : Option World := do
  guard (!s.started.contains src.name)
  let u := log {s with started := src.name :: s.started} (.enter src.name)
  let (cap,t) ← capability u src
  segment ctx src cap src.body t

def launch (ctx : Context) : World → List Source → Option World
  | s,[] => some s
  | s,child :: rest => do
    if s.failed then return s
    let t ← start ctx s child
    launch ctx t rest

def prepare (ctx : Context) (g ordered : Graph) :=
  let w := initial g
  launch ctx {w with pending := ordered.map Source.name} ordered

def unblock (ctx : Context) (s : World) : Bool :=
  s.pending.isEmpty && !includesName ctx.root.name s.started

theorem start_once {ctx s src} (h : (World.started s).contains (Source.name src) = true) :
    start ctx s src = none := by
  unfold start
  rw [h]
  rfl

theorem root_waits {ctx s} (h : unblock ctx s = true) :
    s.pending = [] ∧ ctx.root.name ∉ s.started := by
  obtain ⟨free,fresh⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨List.isEmpty_iff.mp free,?_⟩
  intro already
  have mem := (includes_iff _ _).mpr already
  rw [mem] at fresh
  contradiction

theorem ready_now (ctx : Context) (s : World) (h : s.pending = [])
    (fresh : ctx.root.name ∉ s.started) : unblock ctx s = true := by
  unfold unblock
  rw [h]
  have absent : includesName ctx.root.name s.started = false := by
    cases eq : includesName ctx.root.name s.started with
    | false => rfl
    | true => exact False.elim (fresh ((includes_iff _ _).mp eq))
  rw [absent]
  rfl

end JsProof.Test262.ModuleTree
