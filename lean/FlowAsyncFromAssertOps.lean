import FlowAsyncFromChain
import Test262AsyncIteratorRejectHarnessLaws

/-! The assertion driver can be reused for any subject exposing launch,
one reaction step and a post-assertion hook. Inline and saved subjects
allocate the assertion promise on opposite sides of the launch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromAssertionComposition
open AsyncIteratorReject
open AsyncIteratorReject.Assertion (Handler World Extra Case Model Constructor unit)
open FromSyncComposition (settle link attach allocate on)
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq)
variable {A B S : Type}

abbrev Plan (A B S : Type) := Flow.Linear.Code (World A B S)
abbrev Action (A B S : Type) := Plan A B S Unit

structure Ops (m : Model A B S) where
  launch : Nat → A → Action A B S
  step : Nat → Nat → B → Async.Outcome → Action A B S
  after : Action A B S
  launch_eq : ∀ s id a, store (launch id a) s = m.launch s id a
  step_eq : ∀ s src dst k r, store (step src dst k r) s = m.step s src dst k r
  after_eq : ∀ s, store after s = m.after s

variable {m : Model A B S} (ops : Ops m)

def runCase (c : Case A) : Plan A B S (Nat × Nat) :=
  allocate.bind fun a =>
    match c.place with
    | .inline => allocate.bind fun b => (ops.launch b c.subject).bind fun _ => .done (a,b)
    | _ => (ops.launch a c.subject).bind fun _ => allocate.bind fun b => .done (b,a)

theorem runCase_eq (c : Case A) (s : World A B S) :
    effect (runCase ops c) s =
      (Assertion.runCase m s c).map (fun x => ((x.1,x.2.1),x.2.2)) := by
  rw [runCase,sequence,FromSyncComposition.allocate_eq,Assertion.runCase]
  dsimp only [Option.bind_eq_bind,Option.bind,Assertion.allocate]
  cases c.place with
  | inline =>
    dsimp only
    rw [sequence,FromSyncComposition.allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,ops.launch_eq]
    generalize m.launch _ _ c.subject = launch
    cases launch <;> rfl
  | saved | detached =>
    dsimp only
    rw [Flow.Linear.resume,ops.launch_eq]
    generalize m.launch _ _ c.subject = launch
    cases launch with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence,FromSyncComposition.allocate_eq]
      rfl

theorem wait_eq (s : World A B S) (src dst : Nat) (k : Handler A B) :
    store (on src dst k) s = Assertion.waitOn s src dst k :=
  FromSyncComposition.on_eq _ _ _ _

theorem attach_eq (s : World A B S) (src : Nat) (k : Handler A B) :
    store (attach src k) s = Assertion.attach s src k :=
  FromSyncComposition.attach_eq _ _ _

theorem pending {s t : World A B S} {src dst : Nat} {k : Handler A B}
    (h : Flow.Runs Flow.Linear.machine (on src dst k) s () t) :
    s.extra = t.extra ∧ (t.tasks.queue = s.tasks.queue ∨
      ∃ r, t.tasks.queue = s.tasks.queue ++ [(.client src dst k,r)]) :=
  Assertion.never_inline ((wait_eq _ _ _ _).symm.trans (Flow.Linear.store_iff.mp h))

end JsProof.Test262.FromAssertionComposition
