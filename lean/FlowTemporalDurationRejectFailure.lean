import FlowTemporalDurationRejectClassify

/-!
The failing conversion determines the one possible fault. The plan
takes no expected fault and no candidate fields. A duration string
with a designator lies outside the missing-designator rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

theorem primitive_iff {update : Bool} {v : Values.Datum} :
    primitive update v = some f ↔ PrimitiveFailure update v f := by
  refine ⟨primitive_fails,?_⟩
  intro h
  cases h with
  | missingDesignator no => rw [primitive,no]; rfl
  | _ => rfl

def diagnose (c : TemporalDurationReject.Call) (i : ObjectId) : V → Code S Fault
  | .primitive v => pick (primitive c.updates v)
  | .symbol _ => .done .type
  | .object j => (defaults c i).bind fun d => invalid j d

theorem diagnose_iff : Runs sys (diagnose c i x) w f t ↔ Failure w c i x f ∧ w = t := by
  constructor
  · intro h
    cases x with
    | primitive v =>
      rw [diagnose,pick_iff,primitive_iff] at h
      exact ⟨.primitive h.1,h.2⟩
    | symbol => rw [diagnose] at h; cases h; exact ⟨.symbol,rfl⟩
    | object j =>
      rw [diagnose,Runs.bind_iff] at h
      obtain ⟨_,_,get,read⟩ := h
      obtain ⟨method,rfl⟩ := defaults_iff.mp get
      obtain ⟨⟨_,bad⟩,rfl⟩ := invalid_iff.mp read
      rcases method with ⟨yes,hit⟩ | ⟨no,rfl⟩
      · exact ⟨.update yes hit bad,rfl⟩
      · exact ⟨.arithmetic no bad,rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | primitive ok => exact pick_iff.mpr ⟨primitive_iff.mpr ok,rfl⟩
    | symbol => exact .done
    | arithmetic no bad =>
      exact Runs.bind (defaults_iff.mpr ⟨.inr ⟨no,rfl⟩,rfl⟩) (invalid_iff.mpr ⟨⟨_,bad⟩,rfl⟩)
    | update yes hit bad =>
      exact Runs.bind (defaults_iff.mpr ⟨.inl ⟨yes,hit⟩,rfl⟩) (invalid_iff.mpr ⟨⟨_,bad⟩,rfl⟩)

theorem fault_unique {g : Fault} (first : Failure w c i x f) (second : Failure w c i x g) :
    f = g :=
  (TemporalWorld.deterministic (sys := TemporalWorld.system)
    (diagnose_iff.mpr ⟨first,rfl⟩) (diagnose_iff.mpr ⟨second,rfl⟩)).1

theorem wrong_error {g : Fault} (different : f ≠ g) (h : Failure w c i x f) :
    ¬ TemporalWorld.Trace (diagnose c i x) w g t := by
  intro trace
  exact different (fault_unique h (diagnose_iff.mp (TemporalWorld.trace_iff.mp trace)).1)

end JsProof.Test262.TemporalDurationRejectComposition
