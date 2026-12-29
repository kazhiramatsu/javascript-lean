import Test262AtomicBatch

/-!
A queue projection for a single byte offset and count one. Empty calls have a visible zero result and leave the queue intact. An arbitrary finite history can include registration between any two calls.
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

inductive Input where
  | register (id : Nat)
  | signal
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Attempt := Option Nat
abbrev Attempts := List Attempt

def arrivals : List Input → List Nat
  | [] => []
  | .register x::rest => x :: arrivals rest
  | .signal::rest => arrivals rest

def woke : Attempts → List Nat
  | [] => []
  | none::as => woke as
  | some x::as => x :: woke as

def drive : List Input → List Nat → Attempts × List Nat
  | [],q => ([],q)
  | .register x::rest,q => drive rest (q ++ [x])
  | .signal::rest,q =>
    let next := drive rest q.tail
    (q.head? :: next.1,next.2)

inductive Moves : List Input → List Nat → Attempts → List Nat → Prop where
  | done : Moves [] q [] q
  | park : Moves rest (q ++ [x]) ans after → Moves (.register x::rest) q ans after
  | miss : Moves rest [] ans after → Moves (.signal::rest) [] (none::ans) after
  | grant : Moves rest q ans after → Moves (.signal::rest) (x::q) (some x::ans) after

theorem Moves.driven (ok : Moves ops q ans after) : drive ops q = (ans,after) := by
  induction ok with
  | done => rfl
  | park _ ih => exact ih
  | miss _ ih =>
    change (none::(drive _ []).1,(drive _ []).2) = _
    rw [ih]
  | grant _ ih =>
    simp only [drive,List.head?_cons,List.tail_cons,ih]

theorem drives (ops : List Input) (q : List Nat) :
    Moves ops q (drive ops q).1 (drive ops q).2 := by
  induction ops generalizing q with
  | nil => exact .done
  | cons op rest ih =>
    cases op with
    | register x => exact .park (ih _)
    | signal =>
      cases q with
      | nil => exact .miss (ih _)
      | cons x q => exact .grant (ih _)

theorem moves_iff : drive ops q = (ans,after) ↔ Moves ops q ans after := by
  constructor
  · intro ok
    have h := drives ops q
    rw [ok] at h
    exact h
  · exact Moves.driven

/-- Selection order and residual queue exactly partition the registration
sequence, including calls made against an empty wait list. -/
theorem Moves.fifo (ok : Moves ops q ans after) :
    q ++ arrivals ops = woke ans ++ after := by
  induction ok with
  | done => exact List.append_nil _
  | park _ ih => rw [List.append_assoc] at ih; exact ih
  | miss _ ih => exact ih
  | grant _ ih => exact congrArg (List.cons _) ih

theorem Moves.empty (ok : Moves ops [] ans after) :
    arrivals ops = woke ans ++ after := ok.fifo

theorem Moves.deterministic (ok : Moves ops q ans after)
    (alt : Moves ops q more finish) : ans = more ∧ after = finish :=
  Prod.mk.inj (ok.driven.symm.trans alt.driven)

end JsProof.Test262.AtomicFifo
