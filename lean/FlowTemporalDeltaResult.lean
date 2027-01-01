import FlowTemporalDeltaOptions

/-!
Read settings after the second operand has been copied. Evaluate the
difference from the operands, allocate the result and apply the ten-field
duration helper. The expected fields influence only the last check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalInvalidComposition (test_step)

theorem evaluate_iff (valid : b.payload.valid = true) :
    evaluate since hours m a b x = some d ↔
      (args hours m x).accepts .difference a.payload.family = true ∧
      ∃ unit, Options.unitName x = some unit ∧
        Rounding.DifferenceResult since hours m unit a.payload b.payload d := by
  rw [evaluate]
  constructor
  · intro ok
    obtain ⟨_,opts,next⟩ := GeneratorMeta.unpack ok
    obtain ⟨unit,seen,result⟩ := GeneratorMeta.unpack next
    exact ⟨GeneratorMeta.guarded opts,unit,seen,Rounding.differs result⟩
  · rintro ⟨accepted,unit,seen,h⟩
    rw [accepted,seen]
    exact (TemporalCivilOrder.difference_iff valid).mpr h

def expect (d : Duration) (xs : List Literal) : Code S Unit :=
  seq (ensure (decide (1 ≤ xs.length ∧ xs.length ≤ 10)))
    (assertDuration d (TemporalRound.pad 10 xs))

def compute (since hours : Bool) (m : Mode) (r : TemporalInvalid.Realm)
    (a b : Point) (x : Text) (xs : List Literal) : Code S Unit :=
  match evaluate since hours m a b x with
  | none => .blocked "invalid Temporal difference"
  | some d => seq (result r d) (expect d xs)

theorem compute_iff (valid : b.payload.valid = true) :
    Runs sys (compute since hours m r a b x xs) w () z ↔
      ∃ d, Returned r d w z ∧ Correct since hours m a b x xs d := by
  rw [compute]
  constructor
  · intro run
    cases hit : evaluate since hours m a b x with
    | none => rw [hit] at run; cases run
    | some d =>
      rw [hit] at run
      obtain ⟨_,made,seen⟩ := seq_iff.mp run
      rw [expect,test_step,decide_eq_true_eq,helper_iff] at seen
      obtain ⟨size,asserted,rfl⟩ := seen
      obtain ⟨ok,semantics⟩ := (evaluate_iff valid).mp hit
      obtain ⟨unit,found,diff⟩ := semantics
      exact ⟨_,result_iff.mp made,size,ok,⟨_,found,diff⟩,diff.valid,asserted⟩
  · rintro ⟨d,made,h⟩
    rw [(evaluate_iff valid).mpr ⟨h.options,h.semantics⟩,seq_iff]
    exact ⟨_,result_iff.mpr made,test_step.mpr
      ⟨decide_eq_true h.size,helper_iff.mpr ⟨h.asserted,rfl⟩⟩⟩

def finish (since hours : Bool) (m : Mode) (r : TemporalInvalid.Realm)
    (a b : Point) (opt : ObjectId) (x : Text) (xs : List Literal) : Code S Unit :=
  seq (settings opt hours m x a.payload.family) (compute since hours m r a b x xs)

theorem finish_iff (valid : b.payload.valid = true) :
    Runs sys (finish since hours m r a b i x xs) w () z ↔
    SettingsReadAfter w i hours m x a.payload.family ∧
      ∃ d, Returned r d w z ∧ Correct since hours m a b x xs d := by
  rw [finish,seq_iff]
  constructor
  · rintro ⟨_,settings,done⟩
    obtain ⟨seen,rfl⟩ := settings_iff.mp settings
    exact ⟨seen,(compute_iff valid).mp done⟩
  · exact fun ⟨seen,done⟩ => ⟨_,settings_iff.mpr ⟨seen,rfl⟩,(compute_iff valid).mpr done⟩

end JsProof.Test262.TemporalDeltaComposition
