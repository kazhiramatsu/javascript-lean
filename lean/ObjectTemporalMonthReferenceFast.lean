import ObjectTemporalMonthReferenceSelection

/-!
A proposed pre-1973 date still has to beat every period. Its day
can exclude a period by its boundaries alone. If a proposal is missing
or cannot be validated, use the full two-direction selection.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthReference
open Values (Number Text)
open Civil
open CalendarYear (dateAt)

variable {p : Period} {c : Code} {d m : Nat} {day : Int}
variable {xs : List Period} {s : Civil.System}

theorem beforeEnd {p : Period} (h : (Place.mk p.year m d).fits p.data) :
    p.data.local m d < p.bound := by
  cases m with
  | zero => cases h
  | succ i =>
    cases d with
    | zero => cases h
    | succ j =>
      change (match CalendarMonth.width p.data.widths i with
        | some n => decide (j < n)
        | none => false) = true at h
      cases width : CalendarMonth.width p.data.widths i with
      | none => rw [width] at h; cases h
      | some n =>
        rw [width] at h
        have bound := (Civil.position width (d:=j) (of_decide_eq_true h)).1
        exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _

theorem inside (occurs : Occurs p c d day) : p.holds day := by
  obtain ⟨i,_,_,_,fits,_,_,rfl⟩ := occurs
  exact ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg _),beforeEnd fits⟩

def guess (c : Code) (d : Nat) : List Period → Option Int
  | [] => none
  | p::ps =>
    if pivot ≤ p.data.start then guess c d ps else
    match p.atCode c d with
    | some a => if a < pivot then some a else guess c d ps
    | none => guess c d ps

theorem guessed (hit : guess c d xs = some day) :
    day < pivot ∧ Candidate xs c d day := by
  induction xs with
  | nil => cases hit
  | cons p ps ih =>
    have rest (next : guess c d ps = some day) :
        day < pivot ∧ Candidate (p::ps) c d day :=
      ⟨(ih next).1,split.mpr (.inr (ih next).2)⟩
    rw [guess] at hit
    split at hit
    · exact rest hit
    · split at hit
      · rename_i a found
        split at hit
        · cases hit; exact ⟨by assumption,split.mpr (.inl found)⟩
        · exact rest hit
      · exact rest hit

def earlier (c : Code) (d : Nat) (a : Int) (p : Period) : Bool :=
  if pivot ≤ p.data.start ∨ p.bound ≤ a then true else
  match p.atCode c d with
  | none => true
  | some b => decide (Preferred a b)

theorem compared {a : Int} (primary : a < pivot) (ok : earlier c d a p)
    (occurs : Occurs p c d day) : Preferred a day := by
  rw [earlier] at ok
  have bounded := inside occurs
  split at ok
  · rename_i skip
    refine ⟨fun lt => ⟨primary,?_⟩,fun high => False.elim (Int.not_le.mpr primary high)⟩
    rcases skip with left | right
    · exact False.elim (Int.not_le.mpr lt (Int.le_trans left bounded.1))
    · exact Int.le_trans (Int.le_of_lt bounded.2) right
  · rw [occurrence.mpr occurs] at ok
    exact of_decide_eq_true ok

def quick (xs : List Period) (c : Code) (d : Nat) :=
  match guess c d xs.reverse with
  | some a => if xs.all (earlier c d a) then some a else select c d xs
  | none => select c d xs

theorem allEarlier {a : Int} (ok : xs.all (earlier c d a)) (mem : p ∈ xs) :
    earlier c d a p := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact ok.1
    | tail _ next => exact ih ok.2 next

theorem optimal (hit : quick xs c d = some day) : Best xs c d day := by
  unfold quick at hit
  split at hit
  · rename_i a found
    split at hit
    · rename_i h
      cases hit
      obtain ⟨low,p,mem,valid⟩ := guessed found
      refine ⟨⟨p,List.mem_reverse.mp mem,valid⟩,?_⟩
      rintro b ⟨q,hq,occurs⟩
      exact compared low (allEarlier h hq) occurs
    · exact selected hit
  · exact selected hit

end JsProof.Objects.Temporal.MonthReference
