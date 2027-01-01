import FlowTemporalDeltaDispatch
import Test262TemporalPrecision

/-!
Recover the arithmetic calculation from any allowed derivation. The
single-increment case uses the reverse calendar-window theorem. Larger
increments use positivity and the signed rounding law at the scaled step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

variable {x y : Payload}

theorem multiple_value {width n l h : Int} (positive : 0 < width)
    (lower : 1 ≤ s.increment)
    (chosen : Rounding.Difference s.mode (if since then l-h else h-l)
      (width * s.increment) n) : n = Precision.value since s.mode l h (width * s.increment) := by
  have pos := Precision.scaled positive lower
  exact ((Rounding.signed_iff pos).mpr chosen).symm.trans
    ((Rounding.signed_iff pos).mpr (Precision.direct since s.mode l h pos))

theorem compute_iff (same : x.family = y.family) (valid : y.valid = true)
    (lower : 1 ≤ s.increment) :
    Precision.compute since s x y = some d ↔ Precision.Derivation since s x y d := by
  refine ⟨fun computed => (Precision.computed lower computed).2,?_⟩
  intro h
  rw [Precision.compute]
  cases h with
  | single one good =>
    rw [ite_eq_left one,show (guard (x.family = y.family) : Option Unit) = some () from
      by rw [guard,ite_eq_left same]; rfl]
    exact (TemporalCivilOrder.difference_iff valid).mpr good
  | multiple many form width pos cx cy year chosen displayed =>
    have eq := multiple_value pos lower chosen
    cases eq
    have neq := Ne.symm (Nat.ne_of_lt many)
    rw [ite_eq_right neq,form,width,cx,cy]
    rw [show (guard (x.family = y.family) : Option Unit) = some () from
      by rw [guard,ite_eq_left same]; rfl]
    dsimp only [_root_.Bind.bind,Option.bind]
    rw [guard,ite_eq_left pos]
    dsimp only [Pure.pure]
    by_cases month : x.family = .yearMonth
    · rw [ite_eq_left month,guard,ite_eq_left (year month)]
      exact TemporalCivilOrder.display_iff.mpr displayed
    · rw [ite_eq_right month]
      exact TemporalCivilOrder.display_iff.mpr displayed

end JsProof.Test262.TemporalPrecisionComposition
