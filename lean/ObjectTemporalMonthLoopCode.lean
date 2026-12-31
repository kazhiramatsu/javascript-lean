import ObjectTemporalCivilDifference
import ObjectStringSearchPlan

/-!
Every location in an ISO year maps to one of its twelve ordinary month codes. The default end position for String.prototype.endsWith cannot find the leap suffix in any of them.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthLoop
open Values (Number Text)
open Civil
open Options (ascii)

theorem within {ws : List Nat} {i m d : Nat}
    (hit : locate ws i = some (m,d)) : m ≤ ws.length := by
  induction ws generalizing i m with
  | nil => cases hit
  | cons n ns ih =>
    rw [locate] at hit
    split at hit
    · cases hit
      exact Nat.succ_le_succ (Nat.zero_le _)
    · cases h : locate ns (i-n) with
      | none => rw [h] at hit; cases hit
      | some p =>
        obtain ⟨u,v⟩ := p
        rw [h] at hit
        cases hit
        exact Nat.succ_le_succ (ih h)

theorem basic {m : Nat} (size : m ≤ 12) :
    Strings.Search.position .endsWith (ascii (Code.mk m false).text) (ascii "L") .undef =
      .done (.flag false) := by
  have all : ∀ i : Fin 13, Strings.Search.position .endsWith
      (ascii (Code.mk i.val false).text) (ascii "L") .undef = .done (.flag false) := by
    intro i
    obtain ⟨m,bound⟩ := i
    change Strings.Search.position .endsWith (ascii (Code.mk m false).text) (ascii "L") .undef = _
    iterate 12
      cases m
      · rfl
      rename_i m
    cases m
    · rfl
    · exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.le_add_left _ _)) bound)
  exact all ⟨m,Nat.lt_succ_of_le size⟩

theorem arithmeticCode (year : Int) (m : Nat) :
    (arithmetic .gregory year).code m = ⟨m,false⟩ := rfl

theorem noLeap {k : CalendarYear.Kind} {v : DateValue} (ok : Shift.Valid .iso k v) :
    Strings.Search.position .endsWith (ascii (v.read .iso k).monthCode) (ascii "L") .undef =
      .done (.flag false) := by
  have plan : v.calendarYear = arithmetic .gregory v.place.year := by
    have h := ok.provider
    unfold System.plan at h
    obtain ⟨_,_,hit⟩ := Shift.unpack h
    exact (Option.some.inj hit).symm
  have inside := ok.projection.inverse
  rw [ok.projection.localDay] at inside
  change v.calendarYear.atDay _ = _ at inside
  rw [Year.atDay] at inside
  split at inside
  · have size := within inside
    rw [plan] at size
    change Strings.Search.position .endsWith (ascii (v.calendarYear.code v.place.month).text)
      (ascii "L") .undef = _
    rw [plan,arithmeticCode]
    exact basic size
  · cases inside

end JsProof.Objects.Temporal.MonthLoop
