import FlowLinearLaunch
import FlowLinearObserve

/-!
Execute a list of checks after the last dequeue. Checks may depend on
the actual launch context, pre-drain store and complete sequence of jobs.
All three inputs are returned unchanged when the tests succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs.Launch
open Flow (Runs)
open Flow.Linear (effect observe)

variable {S C J : Type}
abbrev Checks (C S J : Type) := C → S → List J → List (S → Bool)

def validate (op : Flow.Linear.Code S C) (proc : C → Processor S J)
    (limit : C → S → Nat) (checks : Checks C S J) : Task S C J (C × S × List J) :=
  (run op proc limit).bind fun out =>
    embed (observe (checks out.1 out.2.1 out.2.2) (.done out))

def Checked (op : Flow.Linear.Code S C) (proc : C → Processor S J) (limit : C → S → Nat)
    (checks : Checks C S J) (s : S) (c : C) (u : S) (jobs : List J) (t : S) :=
  Flow.VM.Trace (expand proc) (Flow.VM.start (validate op proc limit checks) s)
    (Flow.VM.start (.done (c,u,jobs)) t)

variable {op : Flow.Linear.Code S C} {proc : C → Processor S J}
  {limit : C → S → Nat} {checks : Checks C S J}
  {s u t : S} {c : C} {jobs : List J}

theorem checked_iff :
    Checked op proc limit checks s c u jobs t ↔
      Trace op proc limit s c u jobs t ∧ (checks c u jobs).all (· t) = true := by
  rw [Checked,Flow.VM.execution_iff,validate,Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨out,w,ran,test⟩
    rw [embed_iff,←Flow.Linear.runs_iff,Flow.Linear.observe_iff,Runs.done_iff] at test
    obtain ⟨ok,rfl,rfl⟩ := test
    exact ⟨ran,ok⟩
  · rintro ⟨ran,ok⟩
    exact ⟨_,_,ran,embed_iff.mpr (Flow.Linear.runs_iff.mp
      (Flow.Linear.observe_iff.mpr ⟨ok,.done⟩))⟩

theorem Checked.unique {c' : C} {u' t' : S} {xs : List J}
    (a : Checked op proc limit checks s c u jobs t)
    (b : Checked op proc limit checks s c' u' xs t') :
    c = c' ∧ u = u' ∧ jobs = xs ∧ t = t' :=
  (checked_iff.mp a).1.unique (checked_iff.mp b).1

end JsProof.Test262.LinearJobs.Launch
