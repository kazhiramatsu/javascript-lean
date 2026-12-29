import Test262AtomicRetrySchedule

/-!
Conservation and identities. At a shared address, both wakeups follow registration order regardless of retries. Separate addresses force B then A even if A registered first. An infinite blocking wait returns only to its own agent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

def Pool.known (p : Pool) := p.sentList ++ p.queue

theorem Move.arrived (ok : Move m p c q) :
    ((p.known ++ arrivals [c]).Perm q.known) ∧
    (m = .shared → p.known ++ arrivals [c] = q.known) := by
  cases ok with
  | park ins =>
    rename_i x
    cases p with
    | empty | pair | done => cases ins <;> exact ⟨.refl _,fun _ => rfl⟩
    | single y => cases x <;> cases y <;> cases ins <;> exact ⟨.refl _,fun _ => rfl⟩
    | sent y b => cases b <;> cases x <;> cases y <;> cases ins <;>
        exact ⟨.refl _,fun _ => rfl⟩
  | miss =>
    change (p.known ++ []).Perm _ ∧ (_ → p.known ++ [] = _)
    rw [List.append_nil]
    exact ⟨.refl _,fun _ => rfl⟩
  | wake ok =>
    cases p with
    | empty | done => cases ok
    | sent y b =>
      cases b <;> cases y <;> cases m <;> cases ok <;> exact ⟨.refl _,fun _ => rfl⟩
    | single y | pair y =>
      cases y <;> cases m <;> cases ok <;> first
        | exact ⟨.refl _,fun _ => rfl⟩
        | exact ⟨.swap _ _ [],by intro h; cases h⟩

theorem Steps.arrived (ok : Steps m p cs q) :
    (p.known ++ arrivals cs).Perm q.known ∧
    (m = .shared → p.known ++ arrivals cs = q.known) := by
  induction ok with
  | nil => rw [arrivals,List.append_nil]; exact ⟨.refl _,fun _ => rfl⟩
  | @cons p c mid rest q step _ ih =>
    have merge : arrivals (c::rest) = arrivals [c] ++ arrivals rest := by cases c <;> rfl
    rw [merge,← List.append_assoc]
    exact ⟨(step.arrived.1.append_right _).trans ih.1,
      fun shared => by rw [step.arrived.2 shared,ih.2 shared]⟩

theorem fifo (ok : Steps m .empty cs (.done x)) :
    (arrivals cs).Perm [x,x.other] ∧ (m = .shared → arrivals cs = order cs) ∧
    (∀ v, m = .split v → order cs = [.b,.a]) := by
  have one := ok.arrived
  rw [(delivered ok).1]
  refine ⟨one.1,one.2,?_⟩
  intro v split
  rcases (delivered ok).2.2 with shared|rfl
  · rw [split] at shared; cases shared
  · rfl

/-- The synchronous record has no PromiseCapability. The result initially
stored by DoWait survives a non-expiring suspension. -/
structure Suspended where
  id : Nat
  result : Text

def block (id : Nat) (d : AtomicImmediate.Delay) (l : Layout) (expected value : Int) :
    Option Suspended := do
  guard (AtomicImmediate.choose (AtomicImmediate.compared l expected) value d = none)
  match d with
  | .infinity => some ⟨id,ascii "ok"⟩
  | _ => none

def resume (r : Suspended) : Effect → Option Text
  | .wake id => if id = r.id then some r.result else none
  | _ => none

theorem returns (m : Mode) (x : Agent) :
    ∃ d r, delay m.delay = some d ∧
      block x.id d m.layout 0 (inspected m.layout 0).reply.result = some r ∧
      resume r (.wake x.id) = some (ascii "ok") ∧ resume r (.wake x.other.id) = none ∧
      (∀ polls, report (replies x polls) = [(x,r.result)]) := by
  refine ⟨.infinity,⟨x.id,ascii "ok"⟩,(unbounded m).1,?_,?_,?_,?_⟩
  · cases m with
    | shared => rfl
    | split v => cases v <;> rfl
  · cases x <;> rfl
  · cases x <;> rfl
  · intro polls
    exact Receive.once (receive_iff.mpr ⟨polls,rfl⟩)

theorem wake_only (ok : resume r e = some text) :
    e = .wake r.id ∧ text = r.result := by
  cases e with
  | resolve | send => cases ok
  | wake id =>
    rw [resume] at ok
    split at ok
    · rename_i eq; cases ok; exact ⟨congrArg Effect.wake eq,rfl⟩
    · cases ok

end JsProof.Test262.AtomicRetry
