import FlowAsyncClassAllObserve

/-! Jobs are dispatched on both the reaction label and its payload.
    An invalid box identity or a reaction in the wrong phase has no run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

variable {b : Batch}

def audit (expected : List Datum) : Async.Outcome → BCode Unit
  | .fulfilled (.object 3) => compareAll expected
  | _ => .blocked "invalid aggregate"

def deliver (detached : Bool) : Async.Outcome → BCode Unit
  | .fulfilled (.scalar .undef) => notify detached true
  | .rejected (.testError 0) => notify detached false
  | _ => .blocked "invalid comparison outcome"

theorem audit_exact (expected : List Datum) (r : Async.Outcome) :
    Updates (audit expected r) b (b.audit expected r) := by
  cases r with
  | rejected => exact Goes.blocked
  | fulfilled v =>
    cases v <;> try exact Goes.blocked
    rename_i i
    iterate 3 (cases i <;> first | exact Goes.blocked | rename_i i)
    cases i <;> first | exact Goes.blocked | exact compare_exact _

theorem deliver_exact (detached : Bool) (r : Async.Outcome) :
    Updates (deliver detached r) b (b.deliver detached r) := by
  cases r with
  | fulfilled v =>
    cases v <;> try exact Goes.blocked
    rename_i x
    cases x <;> first | exact Goes.blocked | exact notify_exact _ _
  | rejected v =>
    cases v <;> try exact Goes.blocked
    rename_i id
    cases id <;> first | exact Goes.blocked | exact notify_exact _ _

def perform (detached : Bool) (expected : List Datum) : Turn → BCode Unit
  | (.privateReturn target,.fulfilled (.scalar x))
  | (.publicReturn target,.fulfilled (.scalar x)) => forward target x
  | (.argument p target,.fulfilled (.object id)) =>
    check (id == p.input) (first p target)
  | (.unwrap p target,.fulfilled (.scalar x)) => unwrap p target x
  | (.delegate p target,.fulfilled (.object id)) =>
    check (id == p.inner) (yieldResult p target)
  | (.resolveElement i k,r) => collect i k r
  | (.compare,r) => audit expected r
  | (.notify,r) => deliver detached r
  | _ => .blocked "unexpected class reaction"

theorem perform_exact (detached : Bool) (expected : List Datum) (task : Work) (r : Async.Outcome) :
    Updates (perform detached expected (task,r)) b (AsyncClassAll.perform detached expected b task r) := by
  cases task with
  | resolveElement => exact collect_exact _ _ _
  | compare => exact audit_exact _ _
  | notify => exact deliver_exact _ _
  | outer => exact Goes.blocked
  | privateReturn | publicReturn =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v => cases v <;> first | exact Goes.blocked | exact forward_exact _ _
  | unwrap =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v => cases v <;> first | exact Goes.blocked | exact unwrap_exact _ _ _
  | argument p target =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v =>
      cases v <;> try exact Goes.blocked
      rename_i id
      rw [perform,check,AsyncClassAll.perform]
      split
      · exact first_exact _ _
      · exact Goes.blocked
  | delegate p target =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v =>
      cases v <;> try exact Goes.blocked
      rename_i id
      rw [perform,check,AsyncClassAll.perform]
      split
      · exact yield_exact _ _
      · exact Goes.blocked

end JsProof.Test262.AsyncClassAllComposition
