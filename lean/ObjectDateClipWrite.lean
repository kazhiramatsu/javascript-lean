import ObjectDateTimeClip
import ObjectDateEdit
import ObjectStringConversion

/-! The Number branch of Date.prototype.setTime in §21.4.4. The date
brand is checked before conversion. TimeClip stores invalid even for
magnitudes outside the range of exactly representable integers. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Dates.ClipWrite
open Values (Number)

def arg (n : Number) : Value := .primitive (.number n)

theorem to_number (ops : Strings.Ops S) (h : Heap S) (n : Number) :
    Strings.toNumber ops h (arg n) = some (.normal n,h) := rfl

def run (w : World S) (v : Value) (n : Number) : Step S Epoch :=
  enter w v [arg n] fun i _ _ t => some (.normal (TimeClip.run n),t.put i (TimeClip.run n))

inductive Steps (w : World S) (v : Value) (n : Number) : Completion Epoch → World S → Prop where
  | invalid : w.slot v = none → Steps w v n .typeError w
  | writes : w.slot v = some (i,old) → TimeClip.Clips n e →
      Steps w v n (.normal e) (w.put i e)

variable {w t u : World S} {v : Value} {n : Number} {ans res : Completion Epoch}

theorem run_iff : run w v n = some (ans,t) ↔ Steps w v n ans t := by
  constructor
  · intro eq
    unfold run enter at eq
    cases h : w.slot v with
    | none => rw [h] at eq; cases eq; exact .invalid h
    | some row =>
      obtain ⟨i,old⟩ := row
      rw [h] at eq
      cases eq
      exact .writes h (TimeClip.clips n)
  · intro ok
    cases ok with
    | invalid h => rw [run,enter,h]
    | writes h clipped => rw [run,enter,h,TimeClip.run_iff.mpr clipped]

theorem Steps.unique (a : Steps w v n ans t) (b : Steps w v n res u) :
    ans = res ∧ t = u := by
  have eq := (run_iff.mpr a).symm.trans (run_iff.mpr b)
  cases eq
  exact ⟨rfl,rfl⟩

theorem update {i : ObjectId} {old e : Epoch} (before : w.internal i = some old)
    (clipped : TimeClip.run n = e) :
    Steps w (.object i) n (.normal e) (w.put i e) ∧
    (w.put i e).internal i = some e ∧ (w.put i e).heap = w.heap ∧
    (∀ j, j ≠ i → (w.put i e).internal j = w.internal j) := by
  have h : w.slot (.object i) = some (i,old) := by rw [World.slot,before]; rfl
  exact ⟨.writes h (TimeClip.run_iff.mp clipped),w.put_here i e,rfl,
    fun _ ne => w.put_other ne e⟩

end JsProof.Objects.Dates.ClipWrite
