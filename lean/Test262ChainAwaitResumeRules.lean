import Test262ChainAwaitStartRules

/-!
Fulfillment resumes the saved continuation with a decoded value.
Each comparison either rejects immediately, completes, or suspends
again at the next site with the heap left by this comparison.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.ChainAwait
open Async (Outcome unitResult)

open Values (Datum)

inductive Next (f : Nat) (s : Data) (lhs expected : Datum) :
    List Probe → Option Skipped → Data → Actions → Prop
  | mismatch {rest ending} : Harness.same lhs expected = false →
      Next f s lhs expected rest ending s [.settle 0 (.rejected (.testError 0))]
  | last {ending t ops} : Harness.same lhs expected = true → Close s ending t ops →
      Next f s lhs expected [] ending t ops
  | more {a rest ending t ops} : Harness.same lhs expected = true → Block f s a rest ending t ops →
      Next f s lhs expected (a :: rest) ending t ops

inductive Advance (f : Nat) (s : Data) (k : Continue) (e : Datum)
    (rest : List Probe) (ending : Option Skipped) (v : Async.Value) : Data → Actions → Prop
  | resume {x lhs h t ops} : decode v = some x → finishExpr s.heap k x = some (lhs,h) →
      Next f (note {s with heap := h} lhs e) lhs e rest ending t ops →
      Advance f s k e rest ending v t ops

theorem advance_iff {f s k e rest ending v t ops} :
    advance f s k e rest ending v = some (t,ops) ↔ Advance f s k e rest ending v t ops := by
  constructor
  · intro h
    obtain ⟨x,read,h⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨lhs,w⟩,resume,h⟩ := AsyncEdge.bind_some h
    refine .resume read resume ?_
    dsimp only at h
    cases eq : Harness.same lhs e with
    | false => rw [eq] at h; cases h; exact .mismatch eq
    | true =>
      rw [ite_eq_left eq] at h
      cases rest with
      | nil => exact .last eq (close_iff.mp h)
      | cons => exact .more eq (block_iff.mp h)
  · rintro ⟨read,resume,step⟩
    rw [advance,read]
    dsimp only [bind,Option.bind]
    rw [resume]
    dsimp only
    cases step with
    | mismatch eq => rw [eq]; rfl
    | last eq h => rw [ite_eq_left eq]; exact close_iff.mpr h
    | more eq h => rw [ite_eq_left eq]; exact block_iff.mpr h

inductive Record : Bool → Outcome → List Async.Value → Prop
  | plain {v} : Record true (.fulfilled v) [v]
  | helper {v} : Record false (.fulfilled v) []
  | failed {plain e} : Record plain (.rejected e) [e]

theorem record (plain : Bool) (r : Outcome) : Record plain r (reported plain r) := by
  cases r with
  | fulfilled => cases plain; exact .helper; exact .plain
  | rejected => exact .failed

theorem record_unique {plain r args} (h : Record plain r args) : reported plain r = args := by
  cases h <;> rfl

end JsProof.Test262.ChainAwait
