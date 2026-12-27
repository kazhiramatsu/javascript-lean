import Test262ModuleJSONJobs
import Test262PromiseMethodResolution

/-!
The operand await undefined suspends evaluation before import capability creation. On resumption the async function returns that capability's promise. Reuse the PromiseMethod resolver cells, native deferred job, subscription and forwarding. Report one $DONE argument. The reaction tags mark the three straight-line continuation sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Adopt
open PromiseMethod (World Job Tag assimilate forward deferredJob)
open ModuleImportSpace (namespaceValue result)
open ModuleDynamic (returned)

-- The await continuation carries the suspended outer capability.
-- Its await operand is a pristine fulfilled promise for undefined.
def resume : Tag := .restore ⟨0,0⟩ returned
def use : Tag := .reaction ⟨2,2⟩ (.thenPair (.callback []) .absent)
def notify : Tag := .reaction ⟨3,3⟩ (.thenPair .done .done)

def launch : Option World := do
  let s : World := {nextObject := 1}
  let s ← s.allocate.allocate.attempt ⟨1,1⟩ returned
  let s ← s.listen 1 0 resume
  let s ← s.allocate.listen 0 2 use
  s.allocate.listen 2 3 notify

theorem suspended : ∃ s, launch = some s ∧ s.tasks.fresh = 4 ∧
    s.tasks.queue = [(resume,returned)] ∧ s.tasks.lookup 0 = some (.pending [use]) ∧
    s.tasks.lookup 2 = some (.pending [notify]) ∧ s.tasks.lookup 4 = none :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def pop (s : World) : Option (Job × World) := do
  let j :: rest := s.tasks.queue | none
  return (j,{s with tasks := {s.tasks with queue := rest}})

-- Resolve the *return* with a promise. This consults the native then
-- and schedules the assimilation job even for a fulfilled source.
def unwind : Option World := do
  let ((.restore outer _,r),s) ← pop (← launch) | none
  guard (r = returned)
  s.allocate.attempt outer (.fulfilled (.promise 4))

theorem deferred : ∃ s, unwind = some s ∧ s.tasks.fresh = 5 ∧
    s.tasks.queue = [deferredJob 0 (.promise 4) .builtin] ∧
    s.tasks.lookup 0 = some (.pending [use]) ∧ s.tasks.lookup 4 = some (.pending []) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def publish (s : World) := s.attempt ⟨4,4⟩ namespaceValue

def subscribe (s : World) : Option World := do
  let ((.assimilate id v m,_),s) ← pop s | none
  assimilate s id v m

def ready (early : Bool) : Option World := do
  let s ← unwind
  let s ← if early then publish s >>= subscribe else subscribe s >>= publish
  let ((.forward target ignored,r),s) ← pop s | none
  forward s target ignored r

structure Adopted (s : World) : Prop where
  shared : s.tasks.lookup 0 = some (.settled namespaceValue)
  inner : s.tasks.lookup 4 = some (.settled namespaceValue)
  hidden : s.tasks.lookup 5 = some (.settled returned)
  next : s.tasks.queue = [(use,namespaceValue)]
  quiet : s.tasks.unhandled = []

theorem adopted (early : Bool) : ∃ s, ready early = some s ∧ Adopted s := by
  cases early <;> exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

def after (s : World) (passed : Bool) : Option (Async.Outcome × World) := do
  let ((.reaction user _,v),s) ← pop s | none
  guard (v = namespaceValue)
  let s ← s.attempt user (result passed)
  let ((.reaction done _,r),s) ← pop s | none
  return (r,← s.attempt done returned)

structure Reported (passed : Bool) (r : Async.Outcome) (s : World) : Prop where
  notice : r = result passed
  handler : s.tasks.lookup 2 = some (.settled (result passed))
  done : s.tasks.lookup 3 = some (.settled returned)
  quiet : s.tasks.unhandled = []
  empty : s.tasks.queue = []

theorem reported (passed : Bool) {early s} (ok : ready early = some s) :
    ∃ r t, after s passed = some (r,t) ∧ Reported passed r t := by
  cases early <;> cases ok <;> cases passed <;> exact ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

end JsProof.Test262.DynamicOption.Load.Adopt
