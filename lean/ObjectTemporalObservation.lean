import ObjectTemporalStrings

/-!
Observable results of successful Temporal string conversions. Restrict
comparison and difference to coincident coordinates, for which no
calendar search, rounding, or time-zone transition table is needed.
A failed side condition leaves the operation outside the fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal

deriving instance DecidableEq for Payload

namespace ISO
open Values

inductive Result where
  | value (v : Reading)
  | comparison (sign : Int)
  | equality (answer : Bool)
  deriving Repr, Lean.ToExpr

def Result.valid : Result → Bool
  | .value v => v.payload.valid
  | .comparison n => decide (n = -1 ∨ n = 0 ∨ n = 1)
  | .equality _ => true

def Reading.same (a b : Reading) : Bool :=
  decide (a.payload = b.payload) &&
    (decide (a.payload.family ≠ .zonedDateTime) || decide (a.zone = b.zone))

theorem same_iff {a b : Reading} :
    a.same b = true ↔ a.payload = b.payload ∧
      (a.payload.family ≠ .zonedDateTime ∨ a.zone = b.zone) := by
  rw [Reading.same,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq]

def compareEqual (a b : Reading) : Option Result :=
  if a.payload = b.payload then some (.comparison 0) else none

def difference (a b : Reading) : Option Result :=
  if a.payload = b.payload then some (.value ⟨.duration {},.utc⟩) else none

theorem comparison_iff {a b : Reading} {v : Result} :
    compareEqual a b = some v ↔ a.payload = b.payload ∧ v = .comparison 0 := by
  unfold compareEqual
  split
  · next eq =>
    constructor
    · intro hit; cases hit; exact ⟨eq,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  · next ne => exact ⟨(by intro hit; cases hit),fun h => False.elim (ne h.1)⟩

theorem difference_iff {a b : Reading} {v : Result} :
    difference a b = some v ↔ a.payload = b.payload ∧ v = .value ⟨.duration {},.utc⟩ := by
  unfold difference
  split
  · next eq =>
    constructor
    · intro hit; cases hit; exact ⟨eq,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  · next ne => exact ⟨(by intro hit; cases hit),fun h => False.elim (ne h.1)⟩

/-- Midnight in the projected UTC or fixed zero-offset zone. Lean's
    Euclidean quotient rounds towards the previous day before the epoch. -/
def midnight (ns : Int) : Int := (ns / nsPerDay) * nsPerDay

theorem before_epoch : midnight (-1) = -nsPerDay := by decide

def joinTime (zoned : Bool) (base arg : Reading) : Option Result :=
  match base.payload,arg.payload with
  | .date d,.time t => some (.value ⟨if zoned then .zonedUTC (d.utc t) else .dateTime d t,.utc⟩)
  | .dateTime d _,.time t => some (.value ⟨.dateTime d t,.utc⟩)
  | .zonedUTC n,.time t => some (.value ⟨.zonedUTC (midnight n + t.ns),base.zone⟩)
  | _,_ => none

theorem joined_date (d : Date) (t : Time) :
    joinTime true ⟨.date d,.utc⟩ ⟨.time t,.utc⟩ =
      some (.value ⟨.zonedUTC (d.utc t),.utc⟩) := rfl

theorem replace_time (d : Date) (t old : Time) :
    joinTime false ⟨.dateTime d old,.utc⟩ ⟨.time t,.utc⟩ =
      some (.value ⟨.dateTime d t,.utc⟩) := rfl

theorem zoned_midnight (n : Int) (t : Time) (zone : Zone) :
    joinTime false ⟨.zonedUTC n,zone⟩ ⟨.time t,.utc⟩ =
      some (.value ⟨.zonedUTC (midnight n + t.ns),zone⟩) := rfl

theorem zone_difference (n : Int) :
    let x : Reading := ⟨.zonedUTC n,.utc⟩
    let y : Reading := ⟨.zonedUTC n,.zero⟩
    x.same y = false ∧ compareEqual x y = some (.comparison 0) := by
  dsimp only
  constructor
  · simp only [Reading.same,decide_true,Payload.family,ne_eq,not_true_eq_false,
      decide_false,Bool.false_or,Bool.true_and]
    rfl
  · exact comparison_iff.mpr ⟨rfl,rfl⟩

end ISO
end JsProof.Objects.Temporal
