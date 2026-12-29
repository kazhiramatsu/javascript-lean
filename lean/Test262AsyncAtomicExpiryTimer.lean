import Test262AsyncAtomicExpiryConversion

/-!
Extend timeout-job delivery to arbitrary capability identities at a fresh single-waiter location. A stale timer leaves a later waiter untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicExpiry
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)
open AsyncAtomicNotify (Prototypes Exposed Present WaitState add sleeper)

open AtomicNotify (Waiter Effect)

def expired := ascii "timed-out"

def signal (id : Nat) := Effect.resolve id expired

/-- A timeout checks that the original waiter is still present. The
projection allows a single active waiter at this key. -/
def fire (caller key id : Nat) (s : WaitState S) : Option (WaitState S) :=
  match s.waiting key with
  | [] => some s
  | [w] =>
    if w = sleeper caller id then
      let timeout := Waiter.pending caller id expired
      some {s with
        waiting := fun i => if i = key then [] else s.waiting i
        events := s.events ++ [AtomicNotify.dispatch caller timeout]}
    else some s
  | _ => none

theorem extends_timer {s : WaitState S}
    (old : AsyncAtomicDeadline.expire caller key s = some t) : fire caller key 0 s = some t := by
  unfold AsyncAtomicDeadline.expire at old
  unfold fire
  cases w : s.waiting key with
  | nil => rw [w] at old; exact old
  | cons head tail =>
    cases tail with
    | cons => rw [w] at old; cases old
    | nil =>
      rw [w] at old
      dsimp only at old ⊢
      by_cases eq : head = sleeper caller 0
      · rw [ite_eq_left eq]
        rw [ite_eq_left eq] at old
        exact old
      · rw [ite_eq_right eq] at old
        cases old

theorem registers {s : WaitState S} (free : s.waiting key = []) (caller id : Nat) :
    (add caller key id s).waiting key = [sleeper caller id] := by
  rw [add]
  dsimp only
  rw [ite_eq_left rfl,free]
  rfl

variable {id : Nat}

theorem stale {s : WaitState S} (free : s.waiting key = []) (caller : Nat)
    (different : old ≠ id) :
    fire caller key old (add caller key id s) = some (add caller key id s) := by
  rw [fire,registers free]
  dsimp only
  apply ite_eq_right
  intro same
  exact different (Waiter.pending.inj same).2.1.symm

structure Expired (s t : WaitState S) (caller key id : Nat) : Prop where
  fire : AsyncAtomicExpiry.fire caller key id (add caller key id s) = some t
  output : t.events = s.events ++ [signal id]
  empty : t.waiting key = []
  others : ∀ j, j ≠ key → t.waiting j = s.waiting j
  state : t.extra = s.extra

theorem expires {s : WaitState S} (free : s.waiting key = []) (caller id : Nat) :
    ∃ t, Expired s t caller key id := by
  let timeout := Waiter.pending caller id expired
  let t := { s with waiting := fun i => if i = key then [] else (add caller key id s).waiting i
                    events := s.events ++ [AtomicNotify.dispatch caller timeout] }
  refine ⟨t,?_,?_,ite_eq_left rfl,?_,rfl⟩
  · rw [fire,registers free]
    dsimp only
    rw [ite_eq_left rfl]
    rfl
  · dsimp only [t,timeout,AtomicNotify.dispatch]
    rw [ite_eq_left rfl]
    rfl
  · intro i ne
    exact (ite_eq_right ne).trans (ite_eq_right ne)

theorem Expired.once {s t : WaitState S} (ok : Expired s t caller key id)
    (agent id' : Nat) : AsyncAtomicExpiry.fire agent key id' t = some t := by
  rw [AsyncAtomicExpiry.fire,ok.empty]

theorem Expired.unique {s t u : WaitState S} (a : Expired s t caller key id)
    (b : Expired s u caller key id) : t = u := Option.some.inj (a.fire.symm.trans b.fire)

def released : Nat → List Arg → List Effect
  | _,[] => []
  | n,_::xs => signal n :: released (n+1) xs

end JsProof.Test262.AsyncAtomicExpiry
