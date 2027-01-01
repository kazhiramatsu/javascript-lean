import FlowAsyncIteratorConstructReply
import FlowLinearReview
import Test262AsyncIteratorConstructJobs

/-! After exhaustion, execute every supplied claim before increasing
the trial count. Resetting the constructor-call log happens only after
the last successful claim and before the next trial is started. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorConstructComposition
open AsyncIteratorConstruct hiding store settle
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def inspect (src : Nat) (out : Async.Outcome) (x : Trial) : Action :=
  insist (decide (out = delivered src)) <| .read fun s =>
    fetch s.extra.state.current fun a =>
      insist (a.exhausted && !x.claims.isEmpty) <|
        Flow.Linear.review (Claim.observe a) x.claims (.write (approved s x) (.done ()))

theorem inspect_eq (s : World) (src : Nat) (out : Async.Outcome) (x : Trial) :
    store (inspect src out x) s = AsyncIteratorConstruct.inspect s src out x := by
  rw [inspect,store_test,store_read,AsyncIteratorConstruct.inspect]
  apply continue_eq; intro
  apply store_lookup; intro a
  rw [store_test]
  apply continue_eq; intro
  rw [Flow.Linear.store_review _ (observe a) rfl (fun _ _ => rfl)]
  rfl

theorem claims {s t : World} {src out x}
    (run : Flow.Runs Flow.Linear.machine (inspect src out x) s () t) :
    out = delivered src ∧ t.extra.state.checked = s.extra.state.checked+1 ∧
    t.extra.state.calls = (if x.reset then [] else s.extra.state.calls) ∧
    ∃ a, s.extra.state.current = some a ∧ a.exhausted = true ∧
      ∀ c, c ∈ x.claims → c.observe a = some () :=
  all_claims ((inspect_eq _ _ _ _).symm.trans (Flow.Linear.store_iff.mp run))

def trials (b : Builder) (main : Nat) : List Trial → Action
  | [] => publish main unit
  | x::xs =>
    allocate.bind fun id => (launch b id x.input).bind fun _ =>
      on id main (.step (.verify x xs))

theorem trials_eq (b : Builder) (s : World) (main : Nat) (xs : List Trial) :
    store (trials b main xs) s = AsyncIteratorConstruct.trials b s main xs := by
  cases xs with
  | nil => exact publish_eq _ _ _
  | cons =>
    rw [trials,store_bind,FromSyncComposition.allocate_eq,AsyncIteratorConstruct.trials]
    dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate]
    apply store_after (launch_eq _ _ _ _); intro
    exact FromAssertionComposition.wait_eq _ _ _ _

def step (b : Builder) (src dst : Nat) (event : Event) (out : Async.Outcome) : Action :=
  .read fun s => fetch s.extra.state.current fun a =>
    match event with
    | .answer k => answer a src dst k out
    | .element k =>
      match out with
      | .fulfilled (.scalar d) => write a dst k (.primitive d)
      | _ => .blocked "expected scalar element"
    | .promise k i => receive a dst k i out
    | .closed => publish dst (failed dst)
    | .verify x xs => (inspect src out x).bind fun _ => trials b dst xs

theorem step_eq (b : Builder) (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    store (step b src dst event out) s = AsyncIteratorConstruct.step b s src dst event out := by
  rw [step,store_read,AsyncIteratorConstruct.step]
  apply store_lookup; intro a
  cases event with
  | answer => exact answer_eq _ _ _ _ _ _
  | element =>
    cases out with
    | rejected => rfl
    | fulfilled v =>
      cases v with
      | scalar => exact write_eq _ _ _ _ _
      | _ => rfl
  | promise => exact receive_eq _ _ _ _ _ _
  | closed => exact publish_eq _ _ _
  | verify =>
    dsimp only
    apply store_after (inspect_eq _ _ _ _); intro
    exact trials_eq _ _ _ _

def ops (b : Builder) : FromAssertionComposition.Ops (model b) :=
  ⟨launch b,step b,.done (),launch_eq b,step_eq b,fun _ => rfl⟩

end JsProof.Test262.AsyncIteratorConstructComposition
