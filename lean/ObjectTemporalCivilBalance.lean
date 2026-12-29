import ObjectTemporalCivilDate

/-!
Year boundaries for BalanceNonISODate. An ordinal is zero-based here.
Each crossing consumes one actual provider year, measured in months or
days. Adjacent civil years must also agree on their ISO boundary. Fuel
exhaustion and a missing year are both outside the admitted inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.Temporal.Civil
namespace Balance

inductive Axis where
  | months | days
  deriving Repr, DecidableEq, Lean.ToExpr

def Axis.span : Axis → Year → Int
  | .months, z => z.widths.length
  | .days, z => z.widths.sum

structure Slot where
  year : Int
  plan : Year
  index : Int
  deriving Repr, DecidableEq, Lean.ToExpr

def adjacent (a b : Year) := a.start + (a.widths.sum : Int) = b.start

def move (s : System) (axis : Axis) : Nat → Int → Int → Option Slot
  | 0,_,_ => none
  | n+1,y,i => do
    let z ← s.plan y
    if i < 0 then
      let before ← s.plan (y-1)
      guard (before.start + (before.widths.sum : Int) = z.start)
      move s axis n (y-1) (i + axis.span before)
    else if axis.span z ≤ i then
      let after ← s.plan (y+1)
      guard (z.start + (z.widths.sum : Int) = after.start)
      move s axis n (y+1) (i - axis.span z)
    else return ⟨y,z,i⟩

/-- A chain of one-year moves, with no search bound or assumed
year length in the relation. -/
inductive Moved (s : System) (axis : Axis) : Int → Int → Slot → Prop where
  | inside (p : s.plan y = some z) (low : 0 ≤ i) (high : i < axis.span z) :
      Moved s axis y i ⟨y,z,i⟩
  | left (p : s.plan y = some z) (low : i < 0)
      (earlier : s.plan (y-1) = some before) (touch : adjacent before z)
      (rest : Moved s axis (y-1) (i + axis.span before) w) : Moved s axis y i w
  | right (p : s.plan y = some z) (low : 0 ≤ i) (high : axis.span z ≤ i)
      (later : s.plan (y+1) = some after) (touch : adjacent z after)
      (rest : Moved s axis (y+1) (i - axis.span z) w) : Moved s axis y i w

private theorem unpack {u : Option α} {f : α → Option β} {b : β}
    (ok : (u >>= f) = some b) : ∃ a, u = some a ∧ f a = some b := by
  cases u with
  | none => contradiction
  | some a => exact ⟨a,rfl,ok⟩

variable {s : System} {a : Axis} {y i : Int} {w : Slot}

theorem moved {n : Nat} (ok : move s a n y i = some w) : Moved s a y i w := by
  induction n generalizing y i with
  | zero => contradiction
  | succ n ih =>
    rw [move] at ok
    obtain ⟨z,p,ok⟩ := unpack ok
    split at ok
    · next low =>
      obtain ⟨u,b,ok⟩ := unpack ok
      by_cases touch : u.start + (u.widths.sum : Int) = z.start
      · simp only [guard, touch, ite_true, pure, Pure.pure, bind, Option.bind] at ok
        exact .left p low b touch (ih ok)
      · simp only [guard, touch, ite_false, failure, Alternative.failure, bind, Option.bind] at ok; contradiction
    · next low =>
      split at ok
      · next high =>
        obtain ⟨u,b,ok⟩ := unpack ok
        by_cases touch : z.start + (z.widths.sum : Int) = u.start
        · simp only [guard, touch, ite_true, pure, Pure.pure, bind, Option.bind] at ok
          exact .right p (Int.not_lt.mp low) high b touch (ih ok)
        · simp only [guard, touch, ite_false, failure, Alternative.failure, bind, Option.bind] at ok; contradiction
      · next high =>
        cases ok
        exact .inside p (Int.not_lt.mp low) (Int.not_le.mp high)

theorem Moved.bounds (h : Moved s a y i w) :
    s.plan w.year = some w.plan ∧ 0 ≤ w.index ∧ w.index < a.span w.plan := by
  induction h with
  | inside p lo hi => exact ⟨p,lo,hi⟩
  | left _ _ _ _ _ ih | right _ _ _ _ _ _ ih => exact ih

/-- Crossing an arbitrary number of boundaries leaves the absolute
local day unchanged, including in years with an intercalary month. -/
theorem Moved.day {z : Year} (h : Moved s .days y i w) (p : s.plan y = some z) :
    z.start + i = w.plan.start + w.index := by
  induction h generalizing z with
  | inside hit _ _ =>
    cases Option.some.inj (p.symm.trans hit)
    rfl
  | left hit _ earlier touch _ ih =>
    cases Option.some.inj (p.symm.trans hit)
    rw [← ih earlier, ← touch, Int.add_assoc, Axis.span]
    exact congrArg (_ + ·) (Int.add_comm _ _)
  | right hit _ _ later touch _ ih =>
    cases Option.some.inj (p.symm.trans hit)
    rw [← ih later, ← touch, Int.add_assoc, Axis.span]
    exact congrArg (_ + ·) ((Int.add_comm _ _).trans (Int.sub_add_cancel _ _)).symm

end Balance
end JsProof.Objects.Temporal.Civil
