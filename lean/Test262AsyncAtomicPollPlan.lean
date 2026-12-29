import Test262AsyncAtomicPollLaws

/-!
Any order of the three captured expiration jobs. A causal interleaving admits no slot callback before the corresponding job. The six orders and five paces exhaust the admitted three-element schedules.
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

inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving Repr, Lean.ToExpr, DecidableEq

def Order.triple : Order → Nat × Nat × Nat
  | .abc => (0,1,2) | .acb => (0,2,1)
  | .bac => (1,0,2) | .bca => (1,2,0)
  | .cab => (2,0,1) | .cba => (2,1,0)

def Order.slots (p : Order) : List Nat :=
  let (a,b,c) := p.triple
  [a,b,c]

def slot (i : Nat) := 2+2*i

def tickets (k : Kind) (p : Order) :=
  match k with
  | .single => [0]
  | .group _ => p.slots.map slot

inductive Pace where
  | together | afterTwo | secondPair | firstOnly | separate
  deriving Repr, Lean.ToExpr, DecidableEq

open JsProof.Test262.AsyncAtomicPoll.Task (expiry job)

def timeline (k : Kind) (p : Order) (pace : Pace) : List Task :=
  match k with
  | .single => [expiry 0]
  | .group _ =>
    let (x,y,z) := p.triple
    let a := expiry (slot x)
    let b := expiry (slot y)
    let c := expiry (slot z)
    match pace with
    | .together => [a,b,c,job,job,job]
    | .afterTwo => [a,b,job,c,job,job]
    | .secondPair => [a,b,job,job,c,job]
    | .firstOnly => [a,job,b,c,job,job]
    | .separate => [a,job,b,job,c,job]

/-- Credit is the number of queued slot reactions. Each reaction consumes
one unit. The final assignment handler is a distinct following job. -/
inductive Interleave : List Nat → Nat → List Task → Prop where
  | endJobs : Interleave [] 0 []
  | fire : Interleave ks (n+1) xs → Interleave (i::ks) n (expiry i :: xs)
  | consume : Interleave ks n xs → Interleave ks (n+1) (job :: xs)

def Admitted (k : Kind) (p : Order) (xs : List Task) : Prop :=
  match k with
  | .single => xs = [expiry 0]
  | .group _ => Interleave (tickets k p) 0 xs

theorem admitted (k : Kind) (p : Order) (pace : Pace) : Admitted k p (timeline k p pace) := by
  cases k with
  | single => rfl
  | group big =>
    cases pace with
    | together => exact .fire (.fire (.fire (.consume (.consume (.consume .endJobs)))))
    | afterTwo => exact .fire (.fire (.consume (.fire (.consume (.consume .endJobs)))))
    | secondPair => exact .fire (.fire (.consume (.consume (.fire (.consume .endJobs)))))
    | firstOnly => exact .fire (.consume (.fire (.fire (.consume (.consume .endJobs)))))
    | separate => exact .fire (.consume (.fire (.consume (.fire (.consume .endJobs)))))

theorem cover (ok : Admitted k p xs) : ∃ pace, xs = timeline k p pace := by
  cases k with
  | single => exact ⟨.separate,ok⟩
  | group big =>
    change Interleave [slot p.triple.1,slot p.triple.2.1,slot p.triple.2.2] 0 xs at ok
    cases ok with
    | fire h =>
      cases h with
      | fire h =>
        cases h with
        | fire h =>
          cases h with | consume h =>
            cases h with | consume h =>
              cases h with | consume h =>
                cases h; exact ⟨.together,rfl⟩
        | consume h =>
          cases h with
          | fire h =>
            cases h with | consume h =>
              cases h with | consume h =>
                cases h; exact ⟨.afterTwo,rfl⟩
          | consume h =>
            cases h with | fire h =>
              cases h with | consume h =>
                cases h; exact ⟨.secondPair,rfl⟩
      | consume h =>
        cases h with | fire h =>
          cases h with
          | fire h =>
            cases h with | consume h =>
              cases h with | consume h =>
                cases h; exact ⟨.firstOnly,rfl⟩
          | consume h =>
            cases h with | fire h =>
              cases h with | consume h =>
                cases h; exact ⟨.separate,rfl⟩

end JsProof.Test262.AsyncAtomicPoll
