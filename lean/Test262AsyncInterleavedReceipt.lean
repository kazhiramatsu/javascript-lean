import Test262AsyncInterleavedOrder

/-!
Reusable two-way finite trace reconstruction over Reactions.Engine.
A delivered job at position i is always the head after the preceding
i transitions. Silent jobs consume the same budget as visible jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
/-- A finite evaluator preserving every delivered job. The history is
recovered from the queue at each step. An exhausted budget only permits
quiescence. -/
def receipt {S J : Type} (m : Reactions.Engine S J) : Nat → S → Option (List J × S)
  | 0,s => if (m.queue s).isEmpty then some ([],s) else none
  | n+1,s => do
    match m.queue s with
    | [] => pure ([],s)
    | j :: _ =>
      let u ← m.handle (m.pop s) j
      let (jobs,t) ← receipt m n u
      pure (j::jobs,t)

variable {S J : Type} {m : Reactions.Engine S J} {s t : S} {js : List J} {n : Nat}

theorem receipt_sound (ok : receipt m n s = some (js,t)) :
    Reactions.Runs m s js t ∧ js.length ≤ n := by
  induction n generalizing s js with
  | zero =>
    rw [receipt] at ok
    cases q : m.queue s with
    | nil =>
      rw [q] at ok
      cases ok
      exact ⟨.idle q,Nat.le_refl _⟩
    | cons => rw [q] at ok; cases ok
  | succ n ih =>
    rw [receipt] at ok
    cases q : m.queue s with
    | nil =>
      rw [q] at ok
      cases ok
      exact ⟨.idle q,Nat.zero_le _⟩
    | cons j tail =>
      rw [q] at ok
      dsimp only at ok
      obtain ⟨u,handled,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨⟨seen,out⟩,run,last⟩ := AsyncEdge.bind_some ok
      cases last
      obtain ⟨steps,small⟩ := ih run
      exact ⟨.next q handled steps,Nat.succ_le_succ small⟩

theorem receipt_replay (run : Reactions.Runs m s js t) (small : js.length ≤ n) :
    receipt m n s = some (js,t) := by
  induction run generalizing n with
  | idle q => cases n <;> rw [receipt,q] <;> rfl
  | next q call _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ small)
    | succ n =>
      rw [receipt,q]
      dsimp only
      rw [call]
      change (receipt m n _ >>= _) = _
      rw [ih (Nat.le_of_succ_le_succ small)]
      rfl

theorem receipt_iff : receipt m n s = some (js,t) ↔ Reactions.Runs m s js t ∧ js.length ≤ n :=
  ⟨receipt_sound,fun h => receipt_replay h.1 h.2⟩

end JsProof.Test262.Interleaved
