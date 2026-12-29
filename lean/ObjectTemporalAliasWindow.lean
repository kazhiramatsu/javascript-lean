import ObjectTemporalCivilDate

/-!
A finite certificate for NonISOMonthDayToISOReferenceDate. The
witness year need not be 1972. Consecutive provider rows cover every
later day through December 31, 1972. Skipped years must either lack the
requested month-day or put it beyond the cutoff.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Objects.Temporal.Alias
open Values (Text)
open Civil

def cutoff := beforeYear 1973

def stop (z : Year) : Int := z.start + (z.widths.sum : Int)

def occurrence (z : Year) (c : Code) (d : Nat) : Option Int := do
  let m ← z.ordinal c
  guard ((Place.mk 0 m d).fits z)
  return z.local m d

def Absent (z : Year) (c : Code) (d : Nat) :=
  ∀ j, occurrence z c d = some j → cutoff ≤ j

def later (z : Year) (c : Code) (d : Nat) :=
  match occurrence z c d with
  | none => true
  | some j => decide (cutoff ≤ j)

theorem absent {z : Year} {c : Code} {d : Nat} (ok : later z c d) : Absent z c d := by
  intro j hit
  rw [later,hit] at ok
  exact of_decide_eq_true ok

def covered (s : Civil.System) (c : Code) (d : Nat) : Nat → Int → Int → Bool
  | 0,_,lo => decide (cutoff ≤ lo)
  | n+1,y,lo =>
    if cutoff ≤ lo then true else
    match s.plan y with
    | none => false
    | some z => decide (z.start = lo ∧ lo < stop z) &&
        (later z c d && covered s c d n (y+1) (stop z))

def Excluded (s : Civil.System) (c : Code) (d : Nat) (day : Int) : Prop :=
  ∃ y z, s.plan y = some z ∧ z.start ≤ day ∧ day < stop z ∧ occurrence z c d ≠ some day

variable {s : Civil.System} {c : Code} {d : Nat} {y lo j : Int}

theorem no_later {fuel : Nat} (ok : covered s c d fuel y lo) (lower : lo ≤ j)
    (upper : j < cutoff) : Excluded s c d j := by
  induction fuel generalizing y lo with
  | zero =>
    exact False.elim (Int.not_le.mpr upper (Int.le_trans (of_decide_eq_true ok) lower))
  | succ n ih =>
    rw [covered,ite_eq_right (Int.not_le.mpr (Int.lt_of_le_of_lt lower upper))] at ok
    cases h : s.plan y with
    | none => rw [h] at ok; cases ok
    | some z =>
      rw [h] at ok
      obtain ⟨span,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨after,more⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨e,_⟩ := of_decide_eq_true span
      by_cases lt : j < stop z
      · refine ⟨y,z,h,e.symm ▸ lower,lt,?_⟩
        intro hit
        exact Int.not_le.mpr upper (absent after j hit)
      · exact ih more (Int.not_lt.mp lt)

structure Reference (s : Civil.System) (c : Code) (d : Nat) (y : Int) (m : Nat)
    (ref : Date) : Prop where
  valid : ref.date
  window : beforeYear 1900 ≤ ref.epochDays ∧ ref.epochDays < cutoff
  provider : ∃ z, s.plan y = some z ∧ z.atDay ref.epochDays = some (m,d) ∧
    z.code m = c ∧ occurrence z c d = some ref.epochDays
  latest : ∀ j, ref.epochDays < j → j < cutoff → Excluded s c d j

def certify (z : Year) (c : Code) (d m : Nat) (ref : Date) :=
  let n := ref.epochDays
  ref.date && decide (beforeYear 1900 ≤ n ∧ n < cutoff ∧ z.start ≤ n ∧ n < stop z ∧
    z.atDay n = some (m,d) ∧ z.code m = c ∧ occurrence z c d = some n)

def checked (s : Civil.System) (c : Code) (d : Nat) (y : Int) (m : Nat) (ref : Date) :=
  match s.plan y with
  | none => false
  | some z => certify z c d m ref && covered s c d 8 (y+1) (stop z)

theorem latest {m : Nat} {ref : Date} (ok : checked s c d y m ref) :
    Reference s c d y m ref := by
  unfold checked at ok
  cases h : s.plan y with
  | none => rw [h] at ok; cases ok
  | some z =>
    rw [h] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,v⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨a,b,lower,_,back,code,eq⟩ := of_decide_eq_true v
    refine ⟨valid,⟨a,b⟩,⟨z,h,back,code,eq⟩,?_⟩
    intro day gt upper
    by_cases lt : day < stop z
    · refine ⟨y,z,h,Int.le_trans lower (Int.le_of_lt gt),lt,?_⟩
      intro hit
      exact Int.ne_of_lt gt (Option.some.inj (eq.symm.trans hit))
    · exact no_later more (Int.not_lt.mp lt) upper

end JsProof.Objects.Temporal.Alias
