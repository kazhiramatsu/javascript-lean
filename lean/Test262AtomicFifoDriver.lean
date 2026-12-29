import Test262AtomicFifoJoin

/-!
Each successful call wakes a single agent. The two parent loops check different observations. One client checks the count immediately then joins the complete lists. The other retries an empty signal and stops at the first mismatched return report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

inductive Verdict where
  | success
  | wrongCount (iteration : Nat)
  | wrongJoin (actual wanted : Text)
  | wrongNumber (iteration : Nat) (actual wanted : Text)
  deriving DecidableEq, Repr

def gate (starts : List Nat) (ans : Attempts) : Option Verdict :=
  let actual := woke ans
  if actual.length = starts.length ∧ ans = actual.map some then
    let found := join actual
    let expected := join starts
    if found = expected then some .success else some (.wrongJoin found expected)
  else if actual.length < starts.length ∧ ans = actual.map some ++ [none] then
    some (.wrongCount actual.length)
  else none

theorem gate_completed (result : gate starts ans = some v) :
    v = .success ↔ woke ans = starts := by
  dsimp only [gate] at result
  split at result
  next =>
    split at result
    · rename_i same
      cases result
      exact iff_of_true rfl (join_inj.mp same)
    · rename_i different
      cases result
      exact iff_of_false (by intro h; cases h) (mt join_inj.mpr different)
  next =>
    split at result
    · rename_i early
      cases result
      exact iff_of_false (by intro h; cases h)
        (fun e => (Nat.ne_of_lt early.1) (congrArg List.length e))
    · cases result

/-- The loop retries zero before checking any assertion. A different
agent number is an immediate exception. Any subsequent attempts would
be unreachable, so a longer proposed transcript is rejected. -/
def locking (i : Nat) (starts : List Nat) : Attempts → Option Verdict
  | [] => if starts.isEmpty then some .success else none
  | a::rest =>
    match starts with
    | [] => none
    | x::xs =>
      match a with
      | none => locking i (x::xs) rest
      | some y =>
        if digit y = digit x then locking (i+1) xs rest
        else if rest.isEmpty then some (.wrongNumber i (digit y) (digit x)) else none

theorem lock_completed (result : locking i starts ans = some v) :
    v = .success ↔ woke ans = starts := by
  induction ans generalizing i starts with
  | nil =>
    cases starts with
    | nil => cases result; exact iff_of_true rfl rfl
    | cons => cases result
  | cons a rest ih =>
    cases starts with
    | nil => cases result
    | cons x xs =>
      cases a with
      | none => exact ih result
      | some y =>
        rw [locking] at result
        split at result
        · rename_i equal
          have same := digit_inj.mp equal
          refine (ih result).trans ?_
          exact ⟨fun e => by rw [woke,e,same],fun e => (List.cons.inj e).2⟩
        · rename_i different
          split at result
          · cases result
            exact iff_of_false (by intro bad; cases bad)
              (fun e => different (digit_inj.mpr (List.cons.inj e).1))
          · cases result

def evaluate : Kind → List Nat → Attempts → Option Verdict
  | .spin => gate
  | .lock _ => locking 0

theorem completed (result : evaluate k starts ans = some v) :
    v = .success ↔ woke ans = starts := by
  cases k with
  | spin => exact gate_completed result
  | lock => exact lock_completed result

def Kind.probes : Kind → Nat
  | .spin => 7
  | .lock _ => 9

def Verdict.comparisons (k : Kind) : Verdict → Nat
  | .wrongCount i => 3 + i + 1
  | .wrongNumber i _ _ => 3 * (i+1)
  | _ => k.probes

def wire : Kind → Nat → List Text
  | .spin,i => [digit i]
  | .lock _,i => [ascii "ok",digit i]

def reports (k : Kind) (starts : List Nat) (ans : Attempts) :=
  starts.map digit ++ (woke ans).flatMap (wire k)

end JsProof.Test262.AtomicFifo
