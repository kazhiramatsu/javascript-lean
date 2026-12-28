import ObjectTemporalRoundLaws

/-!
RoundTime uses only the fields starting with the requested unit.
A window of one hour, for instance, discards the whole hours before
rounding to minutes. Carries are put back into the original day.
The day case uses fixed-length days.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

def window : Measure → Int
  | .minute => ISO.Bounds.nsHour
  | .second => 60 * nsPerSecond
  | .millisecond => nsPerSecond
  | .microsecond => 1000000
  | .nanosecond => 1000
  | _ => nsPerDay

theorem positive_window (u : Measure) : 0 < window u := by cases u <;> decide

def localNs (mode : Mode) (unit : Measure) (k x : Int) :=
  let part := x % window unit
  x - part + signed mode part k

structure Wall (mode : Mode) (unit : Measure) (x y : Int) : Prop where
  day : 0 ≤ x ∧ x < nsPerDay
  result : ∃ k q n, step unit = some k ∧ Interval x (window unit) q ∧
    Difference mode (x - q * window unit) k n ∧ y = q * window unit + n

variable {x y k : Int} {u : Measure} {m : Mode}

theorem wall_iff (valid : 0 ≤ x ∧ x < nsPerDay) (length : step u = some k) :
    localNs m u k x = y ↔ Wall m u x y := by
  have h := interval x (positive_window u)
  have kept : x - x % window u = x / window u * window u := by
    rw [← h.gaps.1, Int.sub_sub_self]
  have pos := step_pos length
  constructor
  · intro hit
    refine ⟨valid,k,_,signed m (x % window u) k,length,h,?_,?_⟩
    · rw [h.gaps.1]
      exact (signed_iff pos).mp rfl
    · unfold localNs at hit
      dsimp only at hit
      rw [kept] at hit
      exact hit.symm
  · rintro ⟨_,a,q,n,eq,iv,d,rfl⟩
    have same := Option.some.inj (eq.symm.trans length)
    subst a
    rw [iv.gaps.1] at d
    unfold localNs
    dsimp only
    rw [kept,iv.index,(signed_iff pos).mpr d]

def clock (ns : Int) : Time :=
  let v := (ns % nsPerDay).toNat
  ⟨v/3600000000000,(v/60000000000)%60,(v/1000000000)%60,
    (v/1000000)%1000,(v/1000)%1000,v%1000⟩

def checkedClock (ns : Int) : Option Time :=
  let t := clock ns
  if t.valid && decide ((t.ns : Int) = ns % nsPerDay) then some t else none

structure Balanced (ns : Int) (t : Time) : Prop where
  valid : t.valid = true
  fields : t = clock ns
  recover : (ns / nsPerDay) * nsPerDay + t.ns = ns
  within : 0 ≤ (t.ns : Int) ∧ (t.ns : Int) < nsPerDay

theorem balanced {ns t} (ok : checkedClock ns = some t) : Balanced ns t := by
  unfold checkedClock at ok
  dsimp only at ok
  split at ok
  · next test =>
    cases ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    have pos : 0 < nsPerDay := by decide
    have eq := of_decide_eq_true b
    refine ⟨a,rfl,?_,?_⟩
    · rw [eq,Int.add_comm,Int.mul_comm,Int.emod_add_mul_ediv]
    · rw [eq]
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt pos),Int.emod_lt_of_pos _ pos⟩
  · cases ok

def nextDate (d : Date) : Date :=
  if d.day < days d.year d.month then {d with day := d.day+1}
  else if d.month < 12 then ⟨d.year,d.month+1,1⟩ else ⟨d.year+1,1,1⟩

def advance (d : Date) (ns : Int) : Option Date :=
  if 0 ≤ ns ∧ ns < nsPerDay then some d
  else if ns = nsPerDay ∧ (nextDate d).valid = true ∧
    (nextDate d).epochDays = d.epochDays+1 then some (nextDate d)
  else none

end JsProof.Objects.Temporal.Rounding
