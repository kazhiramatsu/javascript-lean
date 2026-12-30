import Test262TemporalEraValidationRead

/-!
A successful lowercased request and a failed original must use
different spellings. Derive the conversion from the checked Unicode
mapping, with a separate rejection reason for the original text.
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

def Refused (q : Request) : Fault → Prop
  | .type => MissingPair q
  | .range => Unknown q

theorem refused (ok : failureOK q f) : Refused q f := by
  cases f with
  | type => exact incomplete ok
  | range => exact unrecognized ok

theorem incompatible (bad : Refused q f) (good : Accepted q v) : False := by
  cases f with
  | type => exact pair_required bad good
  | range => exact invalid bad good

theorem result (ok : (evaluate q).isSome) : ∃ x, Accepted q x := by
  cases h : evaluate q with
  | none => rw [h] at ok; cases ok
  | some v => exact ⟨v,accepted h⟩

structure Changed (g : Scenario) (a : Row) : Prop where
  fields : TagOrder.ordinary (rowFields a)
  mapping : Strings.Casing.Transformed .lower (ascii a.era) (ascii (lower a))
  arguments : TagOrder.ordinary (arguments g a true)
  created : ∃ x, Accepted (request g a true) x

theorem converted (isCase : g.style = .mixed) (ok : fixed g a) : Changed g a := by
  rw [fixed,isCase] at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,Strings.Casing.transform_iff.mp ok.1.1.2,ok.1.2,result ok.2⟩

theorem different (bad : Refused (request g a false) (fault g.style))
    (t : Changed g a) (mixed : g.style = .mixed) : lower a ≠ a.era := by
  intro same
  have eq : request g a true = request g a false := by
    rw [request,request,mixed]
    dsimp only
    rw [same]
    rfl
  obtain ⟨v,h⟩ := t.created
  rw [eq] at h
  exact incompatible bad h

end JsProof.Test262.TemporalEraValidation
