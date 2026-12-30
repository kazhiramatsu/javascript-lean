import Test262TemporalEraValidationRealm

/-!
Only the case-sensitivity loop retries a failed construction.
Its second call begins after the exception has been caught. A calendar
without eras takes a single successful path.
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
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}

def Retried (strict : Bool) (r : Realm) (g : Scenario) (a : Row) (w t : World S) :=
  if g.style = .mixed then Changed g a ∧ lower a ≠ a.era ∧ Returned strict r g a true w t
  else t = w

inductive Session (strict : Bool) (r : Realm) (e : TypeErrorInfo) (g : Scenario) (a : Row) :
    Bool → World S → World S → Prop where
  | withEra {w u t : World S} : Failure g a → Rejected strict r e g a w u →
    Retried strict r g a u t → Session strict r e g a true w t
  | without {w t : World S} : Ignored g a → Returned strict r g a false w t →
    Session strict r e g a false w t

theorem session (strict : Bool) (live : Live r e g w) (ok : checkRow g yes a) :
    ∃ t, Session strict r e g a yes w t ∧ w.extendsHeap t := by
  cases yes with
  | false =>
    have h := omitted ok
    obtain ⟨x,created⟩ := h.result
    obtain ⟨t,call,ex⟩ := built strict live h.fields created
    exact ⟨t,.without h call,ex⟩
  | true =>
    have h := failed ok
    obtain ⟨u,error,ex⟩ := rejected strict live h
    by_cases mixed : g.style = .mixed
    · obtain ⟨converted,ne⟩ := h.next mixed
      obtain ⟨v,valid⟩ := converted.created
      obtain ⟨t,call,kept⟩ := built strict (live.keep ex) converted.arguments valid
      refine ⟨t,.withEra h error ?_,World.append ex kept⟩
      rw [Retried,ite_eq_left mixed]
      exact ⟨converted,ne,call⟩
    · exact ⟨u,.withEra h error (by rw [Retried,ite_eq_right mixed]),ex⟩

end JsProof.Test262.TemporalEraValidation
