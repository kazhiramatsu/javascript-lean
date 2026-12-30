import Test262TemporalEraValidationComputation

/-!
Each record yields a statement about the prepared input. An
unsupported era property is discarded even if its value is the empty
string and there is no eraYear field in the property bag.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}

structure Failure (g : Scenario) (a : Row) : Prop where
  fields : TagOrder.ordinary (arguments g a false)
  access : a.system.eras.supported
  reason : Refused (request g a false) (fault g.style)
  next : g.style = .mixed → Changed g a ∧ lower a ≠ a.era

structure Ignored (g : Scenario) (a : Row) : Prop where
  fields : TagOrder.ordinary (arguments g a false)
  absent : a.system.eras = .absent
  dropped : (request g a false).prepared.era = none ∧ (request g a false).prepared.eraYear = none
  resolved : (request g a false).prepared.resolveYear a.system.eras = (request g a false).input.year
  result : ∃ x, Accepted (request g a false) x

theorem calendar (g : Scenario) (a : Row) (c : Bool) : (request g a c).system = a.system := by
  unfold request
  dsimp only
  split <;> rfl

theorem family (g : Scenario) (a : Row) (c : Bool) : (request g a c).family = g.family := by
  unfold request
  dsimp only
  split <;> rfl

theorem failed (ok : checkRow g true a) : Failure g a := by
  rw [checkRow,Bool.and_eq_true] at ok
  have h : a.system.eras.supported && failureOK (request g a false) (fault g.style) && fixed g a := ok.2
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have bad := refused h.1.2
  refine ⟨ok.1,h.1.1,bad,fun mixed => ?_⟩
  have changed := converted mixed h.2
  exact ⟨changed,different bad changed mixed⟩

theorem omitted (ok : checkRow g false a) : Ignored g a := by
  rw [checkRow,Bool.and_eq_true] at ok
  have h : decide (a.system.eras = .absent) && (evaluate (request g a false)).isSome := ok.2
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨x,y,z⟩ := ignored (q:=request g a false) (by rw [calendar]; exact h.1)
  rw [calendar] at z
  exact ⟨ok.1,h.1,⟨x,y⟩,z,result h.2⟩

end JsProof.Test262.TemporalEraValidation
