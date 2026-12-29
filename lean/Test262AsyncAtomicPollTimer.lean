import Test262AsyncAtomicPollRegister

/-!
Timeout jobs select the captured waiter. Removing the first matching record preserves the order of all other waiters. A stale job cannot create a reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

open AsyncAtomicNotify (WaitState)

def detach (q : Waiter) : List Waiter → Option (List Waiter)
  | [] => none
  | x::xs => if x = q then some xs else (detach q xs).map (x :: ·)

theorem removed (ok : detach q xs = some ys) :
    ∃ l r, q ∉ l ∧ xs = l ++ q::r ∧ ys = l ++ r := by
  induction xs generalizing ys with
  | nil => cases ok
  | cons x xs ih =>
    rw [detach] at ok
    split at ok
    next eq =>
      cases eq
      cases ok
      exact ⟨[],_,(fun h => by cases h),rfl,rfl⟩
    next ne =>
      cases rest : detach q xs with
      | none => rw [rest] at ok; cases ok
      | some zs =>
        rw [rest] at ok
        cases ok
        obtain ⟨l,r,absent,a,b⟩ := ih rest
        refine ⟨x::l,r,?_,by rw [a]; rfl,by rw [b]; rfl⟩
        intro present
        cases present with
        | head => exact ne rfl
        | tail _ mem => exact absent mem

theorem absent_iff : detach q xs = none ↔ q ∉ xs := by
  induction xs with
  | nil => exact ⟨(fun _ h => by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [detach]
    split
    next eq =>
      subst x
      exact ⟨(fun h => by cases h),fun h => False.elim (h (.head _))⟩
    next ne =>
      rw [Option.map_eq_none_iff,ih]
      constructor
      · intro absent present
        cases present with
        | head => exact ne rfl
        | tail _ mem => exact absent mem
      · exact fun no mem => no (.tail _ mem)

def timeout (caller key i : Nat) (s : WaitState S) : Bool × WaitState S :=
  match detach (sleeper caller i) (s.waiting key) with
  | none => (false,s)
  | some rest =>
    let event := AtomicNotify.dispatch caller (.pending caller i expired)
    (true,{s with waiting := fun j => if j = key then rest else s.waiting j,
                  events := s.events ++ [event]})

theorem inactive {s : WaitState S} :
    timeout caller key i s = (false,s) ↔ sleeper caller i ∉ s.waiting key := by
  rw [timeout,← absent_iff]
  split
  next ok => exact ⟨fun _ => ok,fun _ => rfl⟩
  next _ ok => exact ⟨(fun h => by cases h),fun bad => by rw [bad] at ok; cases ok⟩

theorem timeout_event {s t : WaitState S} (fired : timeout caller key i s = (true,t)) :
    (∃ l r, sleeper caller i ∉ l ∧
      s.waiting key = l ++ sleeper caller i :: r ∧ t.waiting key = l ++ r) ∧
    (∀ j, j ≠ key → t.waiting j = s.waiting j) ∧
    t.extra = s.extra ∧ t.events = s.events ++ [AsyncAtomicExpiry.signal i] := by
  rw [timeout] at fired
  split at fired
  next => cases fired
  next rest ok =>
    cases fired
    obtain ⟨l,r,absent,a,b⟩ := removed ok
    refine ⟨⟨l,r,absent,a,?_⟩,fun _ ne => ite_eq_right ne,rfl,?_⟩
    · exact (ite_eq_left rfl).trans b
    · dsimp only [AtomicNotify.dispatch]
      rw [ite_eq_left rfl]; rfl

theorem singleton {s : WaitState S} (own : s.waiting key = [sleeper caller i]) :
    AsyncAtomicExpiry.fire caller key i s = some (timeout caller key i s).2 ∧
    (timeout caller key i s).1 = true := by
  rw [AsyncAtomicExpiry.fire,timeout,own,detach,ite_eq_left rfl]
  dsimp only
  rw [ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncAtomicPoll
