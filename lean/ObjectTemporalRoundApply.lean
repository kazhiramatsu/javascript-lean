import ObjectTemporalRoundWall

/-!
A successful operation keeps the original brand. For a fixed zone,
the UTC coordinate is accompanied by its constant offset. Day rounding
starts at local midnight, including for a negative epoch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

def checkedWall (m : Mode) (u : Measure) (x : Int) : Option Int :=
  if 0 ≤ x ∧ x < nsPerDay then
    match step u with
    | some k => some (localNs m u k x)
    | none => none
  else none

theorem wall {m u x y} (ok : checkedWall m u x = some y) : Wall m u x y := by
  unfold checkedWall at ok
  split at ok
  · next good =>
    split at ok
    · next _ length => exact (wall_iff good length).mp (Option.some.inj ok)
    · cases ok
  · cases ok

def compute (m : Mode) (u : Measure) (offset : Int) : Payload → Option Payload
  | .instant n => do
    guard (!u.date)
    let k ← step u
    return .instant (instant m n k)
  | .zonedUTC n => do
    let t := (n + offset) % nsPerDay
    let ns ← checkedWall m u t
    return .zonedUTC (n - t + ns)
  | .time t => do
    guard (!u.date)
    let ns ← checkedWall m u t.ns
    return .time (← checkedClock ns)
  | .dateTime d t => do
    let ns ← checkedWall m u t.ns
    return .dateTime (← advance d ns) (← checkedClock ns)
  | _ => none

inductive Rounded (m : Mode) (u : Measure) (offset : Int) : Payload → Payload → Prop where
  | instant {x k y : Int} : u.date = false → step u = some k →
      Chosen (m.unsigned false) x k y → Rounded m u offset (.instant x) (.instant y)
  | zone {n x y : Int} : x = (n+offset)%nsPerDay → Wall m u x y →
      Rounded m u offset (.zonedUTC n) (.zonedUTC (n-x+y))
  | time {x t : Time} {ns : Int} : u.date = false → Wall m u x.ns ns →
      Balanced ns t → Rounded m u offset (.time x) (.time t)
  | dateTime {d e : Date} {x t : Time} {ns : Int} : Wall m u x.ns ns →
      advance d ns = some e → Balanced ns t →
      Rounded m u offset (.dateTime d x) (.dateTime e t)

theorem computed {m u s p v} (ok : compute m u s p = some v) : Rounded m u s p v := by
  cases p <;> rw [compute] at ok
  case instant x =>
    cases b : u.date <;> rw [b] at ok
    · cases e : step u <;> rw [e] at ok
      · cases ok
      cases ok
      exact .instant b e ((rounded_iff (step_pos e)).mp rfl)
    · cases ok
  case zonedUTC n =>
    dsimp only at ok
    cases e : checkedWall m u ((n+s) % nsPerDay) <;> rw [e] at ok <;> cases ok
    exact .zone rfl (wall e)
  case time x =>
    cases b : u.date <;> rw [b] at ok
    · cases e : checkedWall m u x.ns <;> rw [e] at ok
      · cases ok
      next ns =>
        simp only [Bool.not_false,guard,ite_true,bind,Option.bind] at ok
        cases a : checkedClock ns <;> rw [a] at ok <;> cases ok
        exact .time b (wall e) (balanced a)
    · cases ok
  case dateTime d x =>
    cases e : checkedWall m u x.ns <;> rw [e] at ok
    · cases ok
    next ns =>
      simp only [bind,Option.bind] at ok
      cases a : advance d ns <;> rw [a] at ok
      · cases ok
      simp only at ok
      cases b : checkedClock ns <;> rw [b] at ok <;> cases ok
      exact .dateTime (wall e) a (balanced b)
  all_goals cases ok

theorem Rounded.brand {m u s p v} (ok : Rounded m u s p v) : v.family = p.family := by
  cases ok <;> rfl

end JsProof.Objects.Temporal.Rounding
