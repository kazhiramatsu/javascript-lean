import Test262AsyncAtomicDeadlineTimer

/-!
The host schedules timeout and Promise work only after the initial Job completes. Discarding any number of late timer tasks preserves both a result and a failed attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

inductive Task where
  | timeout | check | done
  deriving Repr, DecidableEq

/-- The successful arrow ignores its argument and calls $DONE with
zero arguments. A rejection reaches the unwrapped $DONE directly. -/
def reported (x : Async.Outcome) : List Async.Outcome :=
  if x.isRejection then [x] else []

structure State (S : Type) where
  waiters : WaitState S
  ledger : Ledger
  calls : List (List Async.Outcome)

def drain (caller key : Nat) (checks : List Assertion) : List Task →
    State S → Option (State S)
  | [],s => some s
  | .timeout::xs,s => do
    let t ← expire caller key s.waiters
    drain caller key checks xs {s with waiters := t}
  | .check::xs,s => do
    let t ← direct s.ledger checks
    drain caller key checks xs {s with ledger := t}
  | .done::xs,s => do
    let t ← signal s.ledger
    drain caller key checks xs ⟨s.waiters,t.ledger, s.calls ++ t.reports.map reported⟩

def actions : List Task → List Task
  | [] => []
  | .timeout::xs => actions xs
  | .check::xs => .check :: actions xs
  | .done::xs => .done :: actions xs

theorem invisible (caller key : Nat) (checks : List Assertion) (xs : List Task)
    (s : State S) (clear : s.waiters.waiting key = []) :
    drain caller key checks xs s = drain caller key checks (actions xs) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | timeout =>
      rw [drain,cancelled clear,actions]
      exact ih s clear
    | check =>
      rw [drain,actions,drain]
      cases direct s.ledger checks with
      | none => rfl
      | some t => exact ih {s with ledger := t} clear
    | done =>
      rw [drain,actions,drain]
      cases signal s.ledger with
      | none => rfl
      | some t => exact ih ⟨s.waiters,t.ledger, s.calls ++ t.reports.map reported⟩ clear

structure Reactions (caller key : Nat) (w : WaitState S)
    (checks : List Assertion) (out : ResultLog) : Prop where
  one : Single checks out
  ready : ∃ first queued,
    listen reserved = some first ∧ first.queue = [] ∧
    first.lookup 0 = some (.pending [.examine]) ∧
    deliver first (signals 0 1) = some queued ∧
    queued.queue = [(.examine,fulfilled)] ∧
    ∀ xs, actions xs = [.check,.done] →
      drain caller key checks xs ⟨w,queued,[]⟩ =
        some ⟨w,out.ledger,out.reports.map reported⟩

theorem scheduled {w : WaitState S} (clear : w.waiting key = []) (caller : Nat)
    (checks : List Assertion) : ∃ out, Reactions caller key w checks out := by
  obtain ⟨out,proof⟩ := AsyncAtomicNotify.single_total checks
  obtain ⟨s,t,u,reg,idle,pending,fired,queued,resumed,reported'⟩ := proof.pending
  refine ⟨out,proof,s,t,reg,idle,pending,fired,queued,?_⟩
  intro xs order
  rw [invisible caller key checks xs _ clear,order,drain,resumed]
  change drain caller key checks [.done] ⟨w,u,[]⟩ = _
  rw [drain,reported']
  rfl

theorem reported_iff :
    reported (asserted [notifiedValue] checks) = [] ↔ Verified [notifiedValue] checks := by
  rw [← asserted_iff,asserted]
  split
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

theorem Reactions.once {w : WaitState S}
    (ok : Reactions caller key w checks out) :
    (out.reports.map reported = [[]] ↔ Verified [notifiedValue] checks) ∧
      out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  refine ⟨?_,ok.one.empty,ok.one.clean⟩
  rw [ok.one.once,List.map_cons,← reported_iff]
  exact ⟨fun same => (List.cons.inj same).1,fun eq => by rw [eq]; rfl⟩

end JsProof.Test262.AsyncAtomicDeadline
