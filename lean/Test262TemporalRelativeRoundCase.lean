import ObjectTemporalRelativeRoundResult
import Test262TemporalPrecision
import Test262TemporalTypesDuration

/-!
The expected arrays destructure with zero defaults, in the order of
the ten duration fields. The backward call receives a negated duration
and its own relative date.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}

def site : Site := ⟨.duration,.round⟩

def settings (m : Mode) (unit : Text) : Args := ⟨unit,ascii m.name,none⟩

def evaluate (m : Mode) (a : Date) (d : Duration) (unit : Text) : Option Duration := do
  guard ((settings m unit).accepts .round .duration)
  let f ← Options.unitName unit
  RelativeRound.compute m f a d

def test (m : Mode) (a : Date) (d : Duration) (unit : Text) (xs : List Literal) :=
  decide (1 ≤ xs.length ∧ xs.length ≤ 10) &&
    (evaluate m a d unit).any (fun out =>
      TemporalHelpers.check (.duration out) .duration (TemporalRound.pad 10 xs))

def both (m : Mode) (a b : Date) (d : Duration) (row : Row) :=
  test m a d row.unit row.forward && test m b (negateDuration d) row.unit row.backward

structure Correct (m : Mode) (a : Date) (d : Duration) (unit : Text)
    (expected : List Literal) (out : Duration) : Prop where
  size : 1 ≤ expected.length ∧ expected.length ≤ 10
  options : (settings m unit).accepts .round .duration = true
  evaluation : ∃ f, Options.unitName unit = some f ∧ RelativeRound.Result m f a d out
  valid : out.valid = true
  checked : TemporalHelpers.Matches (.duration out) .duration (TemporalRound.pad 10 expected)

theorem correct (ok : test m a d unit xs = true) : ∃ out, Correct m a d unit xs out := by
  obtain ⟨size,h⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : evaluate m a d unit <;> rw [eq] at h
  · cases h
  obtain ⟨_,valid,eq⟩ := unpack eq
  obtain ⟨u,name,eq⟩ := unpack eq
  have result := RelativeRound.computed eq
  exact ⟨_,of_decide_eq_true size,guarded valid,⟨_,name,result⟩,result.valid,
    TemporalHelpers.matches_check h⟩

theorem small (ok : test m a d unit xs = true) :
    TemporalRound.Expect.small (.fields xs) = true := by
  obtain ⟨_,valid⟩ := correct ok
  exact decide_eq_true (Nat.le_trans valid.size.2 (show 10 ≤ Arrays.maxLength by decide))

end JsProof.Test262.TemporalRelativeRound
