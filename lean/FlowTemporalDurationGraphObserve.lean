import FlowTemporalDurationGraphEpoch

/-!
Observe a duration result through helper fields, an epoch getter or the
primitive positive zero returned by an equal comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationGraphComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Make Stored Ambient Expect Observed Converted Invocation Epoch
  epoch getter Left Compared Env)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}

def onObject (r : Realm) (s : Site) (x : Payload) (i : ObjectId) : Expect → Code S Unit
  | .fields fn xs => seq (stored r i x) (verify x fn xs)
  | .epoch n => seq (stored r i x) <|
      (readEpoch s.family i).bind fun value => ensure (decide (value = n))
  | .zero => .blocked "expected a comparison, received an object"

theorem object_iff : Flow.Runs sys (onObject r s x i expected) w () t ↔
    Observed r s w (.object x) (.object i) expected ∧ w = t := by
  cases expected with
  | fields fn xs =>
    rw [onObject,seq_iff]
    constructor
    · rintro ⟨_,seen,fields⟩
      obtain ⟨hold,rfl⟩ := stored_iff.mp seen
      obtain ⟨matched,rfl⟩ := verify_iff.mp fields
      exact ⟨.fields hold matched,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | fields hold matched =>
        exact ⟨_,stored_iff.mpr ⟨hold,rfl⟩,verify_iff.mpr ⟨matched,rfl⟩⟩
  | epoch n =>
    rw [onObject,seq_iff]
    constructor
    · rintro ⟨_,seen,fields⟩
      obtain ⟨hold,rfl⟩ := stored_iff.mp seen
      obtain ⟨b,_,read,matchValue⟩ := Flow.Runs.bind_iff.mp fields
      obtain ⟨got,rfl⟩ := epoch_iff.mp read
      obtain ⟨eq,rfl⟩ := ensure_iff.mp matchValue
      cases of_decide_eq_true eq
      exact ⟨.nanos hold got,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | nanos hold got =>
        exact ⟨_,stored_iff.mpr ⟨hold,rfl⟩,Flow.Runs.bind_iff.mpr
          ⟨n,_,epoch_iff.mpr ⟨got,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩
  | zero => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩

def observe (r : Realm) (s : Site) (result : TemporalDurationString.Result) (value : V)
    (expected : Expect) : Code S Unit :=
  match result,value,expected with
  | .object x,.object i,exp => onObject r s x i exp
  | .zero,got,.zero => ensure (decide (got = .primitive (.number .posZero)))
  | _,_,_ => .blocked "incompatible duration result"

theorem observe_iff :
    Flow.Runs sys (observe r s result value expected) w () t ↔
      Observed r s w result value expected ∧ w = t := by
  constructor
  · intro h
    cases result with
    | object x =>
      cases value with
      | object i => exact object_iff.mp h
      | _ => cases h
    | zero =>
      cases expected with
      | fields | epoch => cases h
      | zero =>
        obtain ⟨eq,rfl⟩ := ensure_iff.mp h
        cases of_decide_eq_true eq
        exact ⟨.zero,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | fields held matched => exact (object_iff (s := s)).mpr ⟨.fields held matched,rfl⟩
    | nanos held got => exact (object_iff (s := s)).mpr ⟨.nanos held got,rfl⟩
    | zero => exact ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩

end JsProof.Test262.TemporalDurationGraphComposition
