import Test262AsyncNull
import Test262AsyncEdgeComplete
import Test262PromiseSpecTheorems

/-!
Separate reaction rules for the early iterator exit and the asyncTest callback.
Preserve every supported getter or lookup failure through the pending report.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncNull
open Async (Outcome unitResult)

abbrev Commands := List (AsyncEdge.Op Tag)

/-- The field and iterator operations are supplied by the object model.
These rules specify the two reactions and the pending callback separately. -/
inductive Reaction (p : Program) : Phase → Job → Phase → Commands → Prop
  | close {h n exit t log} :
      afterNext p h = some (n,.done exit,t) → observe p t.extra exit = some log →
      Reaction p (.pulling h) (.resume,.fulfilled (.object 4))
        (.waiting ⟨n,t,log⟩) [.settle 0 log.result]
  | success {seen : Snapshot} {v} :
      seen.report.result = .fulfilled v →
      Reaction p (.waiting seen) (.helper,.fulfilled v)
        (.notified seen Async.undef) [.settle 2 unitResult]
  | failure {seen : Snapshot} {e} :
      seen.report.result = .rejected e →
      Reaction p (.waiting seen) (.helper,.rejected e)
        (.notified seen e) [.settle 2 unitResult]

def rules (p : Program) : PromiseSpec.Client Tag Phase where
  start x ops := x = .pulling (opened p {}) ∧
    ops = [.alloc,.alloc,.settle 1 (.fulfilled (.object 4)),.on 1 .resume,.alloc,.on 0 .helper]
  react _ := Reaction p
  accept x := ∃ seen, x = .notified seen Async.undef

variable {p : Program} {s t : Phase} {job : Job} {ops : Commands}

theorem reaction_sound (h : dispatch p s job = some (t,ops)) :
    Reaction p s job t ops := by
  obtain ⟨tag,r⟩ := job
  cases s <;> cases tag <;> try cases h
  · rw [dispatch,resume] at h
    obtain ⟨_,ok,step⟩ := AsyncEdge.bind_some h
    have eq := AsyncEdge.guard_true ok
    subst r
    obtain ⟨⟨n,exit,heap⟩,after,step⟩ := AsyncEdge.bind_some step
    cases exit with
    | done =>
      obtain ⟨log,obs,last⟩ := AsyncEdge.bind_some step
      cases last
      exact .close after obs
    | _ => cases step
  · rw [dispatch,helper] at h
    obtain ⟨_,guarded,last⟩ := AsyncEdge.bind_some h
    have eq := AsyncEdge.guard_true guarded
    cases last
    cases r with
    | fulfilled => exact .success eq.symm
    | rejected => exact .failure eq.symm

theorem Reaction.execute (ok : Reaction p s job t ops) :
    dispatch p s job = some (t,ops) := by
  cases ok with
  | close after obs =>
    rw [dispatch,resume,AsyncEdge.allowed (show Outcome.fulfilled (.object 4) = ready from rfl)]
    rw [after]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [obs]
    rfl
  | success eq | failure eq =>
    rw [dispatch,helper,AsyncEdge.allowed eq.symm]
    rfl

theorem implements (p : Program) : PromiseSpec.Implements p.driver (rules p) := by
  refine ⟨?_,fun _ _ _ _ _ => ⟨reaction_sound,Reaction.execute⟩,?_⟩
  · intro x ops
    change launch p = some (x,ops) ↔ _
    rw [launch,reached_next]
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  · intro x
    change accepted x = true ↔ ∃ seen, x = .notified seen Async.undef
    constructor
    · intro ok
      cases x with
      | notified seen v =>
        have eq : v = Async.undef := of_decide_eq_true ok
        exact ⟨seen,by rw [eq]⟩
      | _ => cases ok
    · rintro ⟨_,rfl⟩
      rfl

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,tok,parsed,h⟩
    exact ⟨ts,p,tok,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,h⟩⟩
  · rintro ⟨ts,p,tok,parsed,h⟩
    obtain ⟨_,accepted⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨_,_,_,tok,parsed,accepted⟩

end JsProof.Test262.AsyncNull
