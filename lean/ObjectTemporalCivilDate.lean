import ObjectTemporalCivilYear

/-!
Month codes name months independently of the ordinal in a particular
year. The leap month follows the month it repeats. Conversions to a
Temporal payload must recover the same position using only its local
day and the supplied calendar year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Civil
open CalendarYear CalendarMonth

structure Code where
  number : Nat
  leap : Bool := false
  deriving Repr, DecidableEq, Lean.ToExpr

def Code.text (c : Code) : String :=
  (if c.number < 10 then "M0" else "M") ++ toString c.number ++
    (if c.leap then "L" else "")

def Year.code (z : Year) (m : Nat) : Code :=
  match z.leapAfter with
  | some n => if m > n then ⟨m-1,decide (m = n+1)⟩ else ⟨m,false⟩
  | none => ⟨m,false⟩

def Year.propose (z : Year) (c : Code) : Nat :=
  match z.leapAfter with
  | none => c.number
  | some l => if c.leap || decide (c.number > l) then c.number+1 else c.number

def Year.ordinal (z : Year) (c : Code) : Option Nat :=
  let n := z.propose c
  if 0 < n ∧ n ≤ z.widths.length ∧ z.code n = c then some n else none

theorem code_of_ordinal {z : Year} {c : Code} {m : Nat} (ok : z.ordinal c = some m) :
    0 < m ∧ m ≤ z.widths.length ∧ z.code m = c := by
  unfold Year.ordinal at ok
  dsimp only at ok
  split at ok
  · cases ok
    assumption
  · contradiction

/-- Invert day-of-year by scanning month widths. Input zero is January
1 for Gregorian years and output components are both one-based. -/
def locate : List Nat → Nat → Option (Nat × Nat)
  | [],_ => none
  | w::ws,i => if i < w then some (1,i+1)
      else (locate ws (i-w)).map fun p => (p.1+1,p.2)

theorem position {ws : List Nat} {i d n : Nat} (hit : width ws i = some n) (lt : d < n) :
    offset ws i + d < ws.sum ∧
    locate ws (offset ws i + d) = some (i+1,d+1) := by
  induction ws generalizing i with
  | nil => cases i <;> contradiction
  | cons a ws ih =>
    cases i with
    | zero =>
      change some a = some n at hit
      obtain rfl := Option.some.inj hit
      change 0 + d < (a::ws).sum ∧ locate (a::ws) (0+d) = _
      rw [Nat.zero_add,List.sum_cons,locate,ite_eq_left lt]
      exact ⟨Nat.lt_of_lt_of_le lt (Nat.le_add_right a _),rfl⟩
    | succ i =>
      obtain ⟨bd,e⟩ := ih (i := i) hit
      have add : offset (a::ws) (i+1) = a + offset ws i := List.sum_cons
      rw [add,Nat.add_assoc,List.sum_cons,locate,ite_eq_right
        (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,e]
      exact ⟨Nat.add_lt_add_left bd _,rfl⟩

def Year.atDay (z : Year) (day : Int) : Option (Nat × Nat) :=
  if z.start ≤ day then locate z.widths (day-z.start).toNat else none

def Year.local (z : Year) (m d : Nat) := z.start + ↑(offset z.widths (m-1) + (d-1))

theorem back {z : Year} {i j n : Nat} (hit : width z.widths i = some n) (lt : j < n) :
    z.atDay (z.local (i+1) (j+1)) = some (i+1,j+1) := by
  unfold Year.atDay Year.local
  rw [ite_eq_left (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)),
    Int.add_comm z.start,Int.add_sub_cancel,Int.toNat_natCast]
  exact (position hit lt).2

structure Place where
  year : Int
  month : Nat
  day : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Place.date (p : Place) (z : Year) := dateAt (z.local p.month p.day)

def Place.fits (p : Place) (z : Year) : Bool :=
  match p.month,p.day with
  | m+1,d+1 => match width z.widths m with
    | some w => decide (d < w)
    | none => false
  | _,_ => false

theorem fits_back {p : Place} {z : Year} (ok : p.fits z) :
    z.atDay (z.local p.month p.day) = some (p.month,p.day) := by
  rcases p with ⟨y,_|m,_|d⟩
  all_goals first | contradiction | skip
  change (match width z.widths m with
    | some w => decide (d < w)
    | none => false) = true at ok
  cases h : width z.widths m with
  | none => rw [h] at ok; contradiction
  | some n =>
    rw [h] at ok
    exact back h (of_decide_eq_true ok)

def Place.valid (p : Place) (k : CalendarYear.Kind) (z : Year) :=
  let d := p.date z
  p.fits z && (d.valid && (decide (d.epochDays = z.local p.month p.day) && (k.make d).valid))

structure Located (p : Place) (z : Year) (k : CalendarYear.Kind) (v : Payload) : Prop where
  dateValid : (p.date z).valid = true
  stored : v = k.make (p.date z)
  valid : v.valid = true
  family : v.family = k.family
  localDay : dayOf v = some (z.local p.month p.day)
  inverse : (dayOf v).bind z.atDay = some (p.month,p.day)

theorem located {p : Place} {k : CalendarYear.Kind} {z : Year} (ok : p.valid k z) :
    Located p z k (k.make (p.date z)) := by
  obtain ⟨fits,other⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨dv,check⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨iso,valid⟩ := Bool.and_eq_true_iff.mp check
  have localDay := local_day k (p.date z)
  rw [of_decide_eq_true iso] at localDay
  refine ⟨dv,rfl,valid,correct_family k _,localDay,?_⟩
  rw [localDay]
  exact fits_back fits

end JsProof.Objects.Temporal.Civil
