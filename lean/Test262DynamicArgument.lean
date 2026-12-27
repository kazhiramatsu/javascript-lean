import Test262DynamicArgumentRun

/-!
Complete Script plus exact dynamic graph, under the pinned asyncHelpers.js convention. The only success path checks both live exports at each suspension and observes exactly one successful completion with no jobs, rejections or pending promises left. Both modes run independently because sloppy property assignment can silently fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Objects.Assign (bind_some_iff)

def replay (strict : Bool) (root : Modules.File) (deps : List Modules.File) : Option Report := do
  guard (Modules.distinct (root.name :: deps.map Modules.File.name))
  let p ← Read.decode strict root.source
  let s ← initial p.pre
  let last ← execute root.name strict ⟨s,beginRun⟩ p.body deps
  finish last.jobs

def check (strict : Bool) : List Modules.File → Bool
  | [] => false
  | root :: deps =>
    match replay strict root deps with
    | some answer => answer.clean
    | none => false

structure Completed (strict : Bool) (root : Modules.File) (deps : List Modules.File)
    (p : Program) (s : State) (t : Context) (r : Report) : Prop where
  files : Modules.distinct (root.name :: deps.map Modules.File.name) = true
  parsed : Read.Parsed strict root.source p
  setup : initial p.pre = some s
  execution : Executes root.name strict ⟨s,beginRun⟩ p.body deps t
  notified : Finished t.jobs r
  clear : Quiet r

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root deps p s t r, files = root :: deps ∧ Completed strict root deps p s t r

theorem sound {strict files} (ok : check strict files = true) : Pass strict files := by
  cases files with
  | nil => cases ok
  | cons root deps =>
    rw [check] at ok
    cases step : replay strict root deps with
    | none => rw [step] at ok; cases ok
    | some r =>
      rw [step] at ok
      unfold replay at step
      obtain ⟨_,valid,step⟩ := bind_some_iff.mp step
      obtain ⟨p,parsed,step⟩ := bind_some_iff.mp step
      obtain ⟨s,init,step⟩ := bind_some_iff.mp step
      obtain ⟨t,exec,step⟩ := bind_some_iff.mp step
      exact ⟨root,deps,p,s,t,r,rfl,guard_ok valid,Read.parsed parsed,init,
        executes_iff.mp exec,finished step,quiet ok⟩

def bothModes (files : List Modules.File) : Bool := check false files && check true files

theorem both {files} (ok : bothModes files = true) : ∀ strict, Pass strict files := by
  rw [bothModes,Bool.and_eq_true] at ok
  intro strict
  cases strict with
  | false => exact sound ok.1
  | true => exact sound ok.2

theorem Completed.observations {strict root deps p s t r}
    (h : Completed strict root deps p s t r) :
    p.body.length = deps.length ∧ r.calls = [returned] ∧ r.pool.queue = [] ∧
      r.pool.unhandled = [] ∧
      (∀ i, i < r.pool.fresh → ∃ v, r.pool.lookup i = some (.settled (.fulfilled v))) :=
  ⟨h.execution.count,h.notified.once,h.clear.jobs,h.clear.unhandled,h.clear.settled⟩

end JsProof.Test262.DynamicArgument
