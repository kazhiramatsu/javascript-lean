import ObjectTemporalBounds

/-!
The range decision is separate from parsing. Failure to decode is
not evidence for RangeError. A wall-date failure and a failure of the
balanced instant are distinguished, including when both would fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO.Bounds
open Values

inductive Reason where
  | wall | payload | reference
  deriving Repr, DecidableEq, Lean.ToExpr

def Stamp.reason (v : Stamp) : Option Reason :=
  if !v.wallOK then some .wall
  else if !v.payload.valid then some .payload else none

variable {v : Stamp} {d : Date} {t : Time} {z : Option Int} {n : Int} {p : Policy}

theorem valid_iff : v.valid = true ↔ v.reason = none := by
  rw [Stamp.valid,Stamp.reason]
  cases v.wallOK <;> cases v.payload.valid <;> decide

theorem instant_range : (Stamp.mk (.instant n) none none).valid = true ↔
    -limit ≤ n ∧ n ≤ limit := instant_iff n

theorem fixed_range (d : Date) (t : Time) (z : Option Int) (n : Int) (p : Policy) :
    (Stamp.fixed d t z n p).valid = true ↔
      (p.checkWall = true → d.epochDays.natAbs ≤ 100000000) ∧
      -limit ≤ d.utc t - n ∧ d.utc t - n ≤ limit := by
  unfold Stamp.valid Stamp.wallOK Stamp.fixed
  cases p.checkWall <;>
    simp only [Bool.and_eq_true,ite_true,Bool.false_eq_true,ite_false,
      Option.all,inDays,decide_eq_true_eq,Payload.valid,instant_iff,
      true_implies,false_implies]

theorem fixed_boundary (day : d.epochDays.natAbs > 100000000)
    (ok : validInstant (d.utc t - n) = true) (z : Option Int) :
    (Stamp.fixed d t z n .use).valid = true ∧
    (Stamp.fixed d t z n .ignore).valid = true ∧
    (Stamp.fixed d t z n .prefer).reason = some .wall ∧
    (Stamp.fixed d t z n .reject).reason = some .wall := by
  have bad : inDays d = false := decide_eq_false (Nat.not_le_of_lt day)
  have one : (Stamp.fixed d t z n .use).valid = true := by
    change true && validInstant (d.utc t - n) = true
    rw [ok]; rfl
  have two : (Stamp.fixed d t z n .reject).reason = some .wall := by
    have wall : (Stamp.fixed d t z n .reject).wallOK = false := bad
    rw [Stamp.reason,wall]; rfl
  exact ⟨one,one,two,two⟩

theorem exact_designator (d : Date) (t : Time) (z : Option Int) (p : Policy) :
    fixedTime d t z p .utc = some ⟨.zonedUTC (d.utc t),z,none⟩ := rfl

theorem date_start :
    (Stamp.mk (.date ⟨-271821,4,19⟩) none none).valid = true ∧
    (Stamp.mk (.dateTime ⟨-271821,4,19⟩ {}) none none).reason = some .payload ∧
    (Stamp.mk (.dateTime ⟨-271821,4,19⟩ {nanosecond := 1}) none none).valid = true := by decide

theorem date_end :
    (Stamp.mk (.dateTime ⟨275760,9,13⟩ ⟨23,59,59,999,999,999⟩) none none).valid = true ∧
    (Stamp.mk (.dateTime ⟨275760,9,14⟩ {}) none none).reason = some .payload := by decide

end JsProof.Objects.Temporal.ISO.Bounds
