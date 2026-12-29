import Test262ModuleDfsSyntax
import Test262ModuleScheduleRun

/-!
Function declarations are hoisted at link time. The owning module and
name identify a single function per declaration. Reads through imports
must resolve to those very bindings before a call can take place. The
only mutable property is the fresh order array on the recorder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleDfs
open Values
open ModuleTraversal (Code Trace)
open ModuleSchedule (Log)

def Program.code (p : Program) : Code :=
  (p.name,⟨p.root.deps,[]⟩)::p.children.map (fun (x,b) => (x,⟨[b.parent],[]⟩))

def functions := ["evaluated","check"]

def rootRecord (r : Root) : Modules.Record :=
  Modules.record (r.deps.map (fun x => .request {name := x} .effect) ++
    functions.flatMap (fun x => [.declaration x .unsupported,.publish x x]))

def Child.record (b : Child) : Modules.Record :=
  let names := if b.check.isSome then functions else ["evaluated"]
  Modules.record (names.map (fun k => .request {name := b.parent} (.named k k)))

def Program.db (p : Program) : Modules.Table :=
  (p.name,.valid (rootRecord p.root)) :: p.children.map (fun (x,b) => (x,.valid b.record))

structure Frame where
  log : Log := {}
  request : Option String := none
  deriving Repr

def record (s : Log) (name : Text) : Option Log := do
  let initial ← if s.entries.isNone then ModuleSchedule.apply s .clear else some s
  ModuleSchedule.apply initial (.push name)

theorem first (name : Text) :
    record {} name = some { entries := some [.text name] } := rfl

theorem pushed {s : Log} {vs} (old : s.entries = some vs) (name)
    (room : vs.length < 4294967295) :
    record s name = some {s with entries := some (vs ++ [.text name])} := by
  simp only [record,old,Option.isNone_some,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
    Option.bind_some,ModuleSchedule.apply,room]
  rfl

def linked (p : Program) (b : Child) (key : String) :=
  decide (ModuleLive.resolve p.db b.parent key = some (.found ⟨p.name,key⟩))

def action (p : Program) (s : Frame) (name : String) : Option Frame := do
  let b ← p.children.lookup name
  guard (linked p b "evaluated")
  let req ← if let some target := b.check then do
    guard (s.request.isNone && linked p b "check")
    pure (some target)
  else pure s.request
  return ⟨← record s.log b.value,req⟩

-- The check function registers a continuation. No continuation can run
-- on the current synchronous evaluation stack. Record the entire walk
-- before the import callback can inspect the array.
def effects (p : Program) : Frame → Trace → Option Frame
  | s,[(x,0)] => if x = p.name then some s else none
  | s,(x,0)::k::ks => do effects p (← action p s x) (k::ks)
  | _,_ => none

inductive Calls (p : Program) : Frame → Trace → Frame → Prop where
  | stop : Calls p s [(p.name,0)] s
  | next : action p s x = some u → Calls p u (k::ks) t → Calls p s ((x,0)::k::ks) t

theorem called {p s trace t} (ok : effects p s trace = some t) :
    Calls p s trace t := by
  induction trace generalizing s with
  | nil => cases ok
  | cons head xs ih =>
    obtain ⟨x,_|i⟩ := head
    · cases xs with
      | nil =>
        rw [effects] at ok
        split at ok
        next eq => cases eq; cases ok; exact .stop
        next => contradiction
      | cons k ks =>
        rw [effects] at ok
        obtain ⟨u,step,ok⟩ := Objects.Assign.bind_some_iff.mp ok
        exact .next step (ih ok)
    · cases ok

theorem Calls.unique {p s trace a b} (h : Calls p s trace a) (k : Calls p s trace b) : a = b := by
  induction h with
  | stop => cases k; rfl
  | next step _ ih =>
    cases k with
    | next nextStep tail =>
      cases Option.some.inj (step.symm.trans nextStep)
      exact ih tail

end JsProof.Test262.ModuleDfs
