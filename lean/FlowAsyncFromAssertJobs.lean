import FlowAsyncFromAssertDrive
import FlowLinearGuard

/-! An observer job inspects the rejection before recording approval.
Resolvers transfer the original outcome and resolve their own child
with undefined. The final report runs as a separate client job. -/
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
open Flow.Linear (require store_require)
variable {m : Model A B S} (ops : Ops m)

def transfer (dst target : Nat) (out : Async.Outcome) : Action A B S :=
  (settle target out).bind fun _ => settle dst unit

theorem transfer_eq (s : World A B S) (dst target : Nat) (out : Async.Outcome) :
    store (transfer dst target out) s = Assertion.transfer s dst target out := by
  rw [transfer,store_then,FromSyncComposition.settle_eq,Assertion.transfer]
  cases s.settle target out with
  | none => rfl
  | some t => exact FromSyncComposition.settle_eq _ _ _

def approve (dst subject : Nat) (c : Constructor) (out : Async.Outcome) : Action A B S :=
  insist (Assertion.identifies subject out c)
    ((Flow.Linear.modify fun s =>
      {s with extra := {s.extra with approvals := s.extra.approvals ++ [c]}}).bind
        fun _ => settle dst unit)

theorem approve_eq (s : World A B S) (dst subject : Nat) (c : Constructor)
    (out : Async.Outcome) :
    store (approve dst subject c out) s = Assertion.inspect s dst subject c out := by
  rw [approve,store_test,store_then,modify_eq,Assertion.inspect]
  cases Assertion.identifies subject out c with
  | false => rfl
  | true => exact FromSyncComposition.settle_eq _ _ _

def report (dst : Nat) : Action A B S :=
  (Flow.Linear.modify fun s =>
    {s with extra := {s.extra with reports := s.extra.reports ++ [[]]}}).bind
      fun _ => settle dst unit

def client : FromSyncComposition.Handler (Handler A B) (Extra S) :=
  fun src dst msg out => match msg with
    | .step k => ops.step src dst k out
    | .carrier t | .resolve t => transfer dst t out
    | .observe id c => approve dst id c out
    | .install => require (out = unit) (attach src (.resolve dst))
    | .after cs => require (out = unit) (ops.after.bind fun _ => drive ops dst cs)
    | .report => require (out = unit) (report dst)

theorem handles : FromSyncComposition.Handles (client ops) (Assertion.handle m) := by
  intro s src dst k r
  cases k with
  | step => exact ops.step_eq _ _ _ _ _
  | carrier | resolve => exact transfer_eq _ _ _ _
  | observe => exact approve_eq _ _ _ _ _
  | install =>
    dsimp only [client,Assertion.handle]
    rw [store_require,attach_eq]
  | after cs =>
    dsimp only [client,Assertion.handle]
    rw [store_require,store_then,ops.after_eq]
    cases (guard (r = unit) : Option Unit) with
    | none => rfl
    | some =>
      cases m.after s with
      | none => rfl
      | some => exact drive_eq _ _ _ _
  | report =>
    dsimp only [client,Assertion.handle]
    rw [store_require,report,store_then,modify_eq]
    cases (guard (r = unit) : Option Unit) with
    | none => rfl
    | some => exact FromSyncComposition.settle_eq _ _ _

def Passed (cs : List (Case A)) (t : World A B S) : Prop :=
  FromSyncComposition.Checked (handles ops) (start ops cs) (Assertion.complete cs)
    96 (initial m) t

theorem passed_iff {cs : List (Case A)} {t : World A B S} :
    Passed ops cs t ↔ Assertion.Passed m cs t := by
  rw [Passed,FromSyncComposition.checked_iff,start_eq]; rfl

theorem Passed.effects {cs : List (Case A)} {t : World A B S} (run : Passed ops cs t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [[]] ∧
      t.extra.approvals = cs.map Case.expected :=
  ((passed_iff ops).mp run).effects

end JsProof.Test262.FromAssertionComposition
