import Test262AsyncRejectPhase
import Test262AsyncDelegateQueue
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Step)
open Async (Outcome)

def Link.after (link : Link) (e : Async.Value) : List Event :=
  [.resumed link.layer e] ++ (if link.layer = .bridge then [.readReturn] else []) ++
    [.assigned link.output e]

def Link.job (link : Link) (e : Async.Value) : Step :=
  ⟨.reaction (.resume,.rejected e),[.settle link.output (.rejected e)]⟩

inductive Cascade : Outcome → List Link → List Step → List Event → Outcome → Prop where
  | done {r} : Cascade r [] [] [] r
  | forward {k : Link} {e middle rest jobs events out} :
    Forward k.layer (.rejected e) middle → Cascade middle rest jobs events out →
    Cascade (.rejected e) (k::rest) (k.job e :: jobs) (k.after e ++ events) out

def jobs (xs : List Link) (e : Async.Value) := xs.map fun k => k.job e
def events (xs : List Link) (e : Async.Value) := xs.flatMap fun k => k.after e

theorem cascade (xs : List Link) (e : Async.Value) :
    Cascade (.rejected e) xs (jobs xs e) (events xs e) (.rejected e) := by
  induction xs with
  | nil => exact .done
  | cons k ks ih => exact .forward ((forward_iff _ _ _).mpr rfl) ih

theorem Cascade.outputs {input : Outcome} {xs : List Link} {steps trace out}
    (h : Cascade input xs steps trace out) (e : Async.Value) (given : input = .rejected e) :
    steps = jobs xs e ∧ trace = events xs e ∧ out = .rejected e := by
  induction h generalizing e with
  | done => exact ⟨rfl,rfl,given⟩
  | forward ran _ ih =>
    cases Outcome.rejected.inj given
    obtain ⟨rfl,rfl,last⟩ := ih _ ((forward_iff _ _ _).mp ran)
    exact ⟨rfl,rfl,last⟩

theorem Cascade.unique {xs : List Link} {e : Async.Value} {steps trace out}
    (h : Cascade (.rejected e) xs steps trace out) :
    steps = jobs xs e ∧ trace = events xs e ∧ out = .rejected e := h.outputs e rfl

theorem Cascade.steps {xs : List Link} {e : Async.Value} {steps trace out}
    (h : Cascade (.rejected e) xs steps trace out) : steps.length = xs.length := by
  rw [h.unique.1,jobs,List.length_map]

end JsProof.Test262.AsyncReject
