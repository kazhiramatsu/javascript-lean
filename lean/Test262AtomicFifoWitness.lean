import Test262AtomicFifoTranscript

/-!
Independent order and count counterexamples. A retry with no eventual progress gives no verdict. Every admissible order has a successful history with exactly one report group per notification.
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

def paired : List Nat → List Input
  | [] => []
  | x::xs => .register x :: .signal :: paired xs

theorem paired_calls (ids : List Nat) :
    arrivals (paired ids) = ids ∧ Moves (paired ids) [] (ids.map some) [] := by
  induction ids with
  | nil => exact ⟨rfl,.done⟩
  | cons x _ ih => exact ⟨congrArg (List.cons x) ih.1,.park (.grant ih.2)⟩

theorem allHit (ids : List Nat) : woke (ids.map some) = ids := by
  induction ids with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem lock_hit (ids : List Nat) (i : Nat) :
    locking i ids (ids.map some) = some .success := by
  induction ids generalizing i with
  | nil => rfl
  | cons x ids ih =>
    rw [List.map_cons,locking,ite_eq_left rfl]
    exact ih _

theorem passing (admitted : ValidOrder k starts) :
    Transcript k starts (paired starts) (starts.map some) [] .success := by
  obtain ⟨a,b⟩ := paired_calls starts
  refine ⟨admitted,a.symm ▸ admitted.1,b,?_⟩
  cases k with
  | lock => exact lock_hit _ _
  | spin =>
    rw [evaluate,gate,allHit]
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left rfl]

theorem missed : Transcript .spin agents
    [.signal,.register 0,.register 1,.register 2] [none] agents (.wrongCount 0) :=
  ⟨direct _,.refl _,.miss (.park (.park (.park .done))),by kernel_rfl⟩

theorem reordered : Transcript .spin agents
    [.register 1,.register 0,.register 2,.signal,.signal,.signal]
    [some 1,some 0,some 2] [] (.wrongJoin (ascii "102") (ascii "012")) :=
  ⟨direct _,.swap 0 1 [2],.park (.park (.park (.grant (.grant (.grant .done))))),by kernel_rfl⟩

theorem mismatch (big : Bool) : Transcript (.lock big) agents
    [.register 1,.signal,.register 0,.register 2]
    [some 1] [0,2] (.wrongNumber 0 (ascii "1") (ascii "0")) :=
  ⟨direct _,.swap 0 1 [2],.park (.grant (.park (.park .done))),by rfl⟩

/-- Any finite number of polls while the list is empty extends a valid
lock transcript without changing its first success or first failure. -/
theorem retry (ok : Transcript (.lock big) (x::xs) ops ans after v) (n : Nat) :
    Transcript (.lock big) (x::xs) (List.replicate n .signal ++ ops)
      (List.replicate n none ++ ans) after v := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact ⟨ih.admission,ih.registered,.miss ih.selected,ih.parent⟩

theorem no_terminal (n : Nat) (big : Bool) :
    Moves (List.replicate n .signal) [] (List.replicate n none) [] ∧
    evaluate (.lock big) agents (List.replicate n none) = none := by
  induction n with
  | zero => exact ⟨.done,rfl⟩
  | succ _ ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact ⟨.miss ih.1,ih.2⟩

end JsProof.Test262.AtomicFifo
