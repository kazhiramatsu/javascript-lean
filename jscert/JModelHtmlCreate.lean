import JModelHtmlEffects

/-!
Specialize the host to the registered primitive strings and throwing
objects. Resolve the receiver before the argument conversion and check
that each quoted attribute has the prescribed escaping.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.HtmlCall
open Test262 Test262.AnnexHtml
open Values (Text)
open Flow (Plan Runs)
open Flow.Linear (Code machine fetch fetching insist insisting require require_iff)
variable {W Q R : Type} {sys : Flow.System W Q R} {s t u : W}
  {m : Method} {r v : AnnexHtml.Input} {x y : Text} {e : AnnexHtml.Fault}
  {z : ResultTrace} {name : String} {a : Assertion} {d : AnnexHtml.Decl}
  {xs : List Assertion} {log : List ResultTrace}

def coerce (_ : Event) (x : AnnexHtml.Input) : Code W AnnexHtml.Outcome :=
  fetch (stringOf x) .done

theorem conversion {out : AnnexHtml.Outcome} {event : Event} :
    Runs machine (coerce event v) s out t ↔ stringOf v = some out ∧ s = t := by
  rw [coerce,fetching]
  constructor
  · rintro ⟨_,value,done⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨value,rfl⟩
  · rintro ⟨value,rfl⟩
    exact ⟨_,value,.done⟩

theorem created :
    Runs machine (invoke coerce m r v) s z t ↔ Created m r v z ∧ s = t := by
  constructor
  · intro run
    cases ready : coercible r with
    | false =>
      obtain ⟨rfl,rfl⟩ := (rejected ready).mp run
      exact ⟨.rejected ready,rfl⟩
    | true =>
      rw [invoke,ite_eq_left ready,Runs.bind_iff] at run
      obtain ⟨left,_,one,rest⟩ := run
      obtain ⟨get,rfl⟩ := conversion.mp one
      cases left with
      | abrupt err =>
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
        exact ⟨.receiverError ready get,rfl⟩
      | normal text =>
        rw [receiver] at rest
        cases field : m.fieldName with
        | none =>
          rw [field] at rest
          obtain ⟨valid,rfl,rfl⟩ := complete.mp rest
          exact ⟨.plain ready get field valid,rfl⟩
        | some name =>
          rw [field] at rest
          obtain ⟨right,_,two,done⟩ := Runs.bind_iff.mp rest
          obtain ⟨arg,rfl⟩ := conversion.mp two
          cases right with
          | abrupt err =>
            obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
            exact ⟨.valueError ready get field arg,rfl⟩
          | normal value =>
            obtain ⟨valid,rfl,rfl⟩ := complete.mp done
            exact ⟨.field ready get field arg (escaped_iff.mpr rfl) valid,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | rejected bad => exact (rejected bad).mpr ⟨rfl,rfl⟩
    | receiverError ready get => exact receiver_error ready (conversion.mpr ⟨get,rfl⟩)
    | valueError ready get field arg =>
      exact attribute_error ready field (conversion.mpr ⟨get,rfl⟩) (conversion.mpr ⟨arg,rfl⟩)
    | plain ready get field valid =>
      rw [invoke,ite_eq_left ready,Runs.bind_iff]
      refine ⟨_,_,conversion.mpr ⟨get,rfl⟩,?_⟩
      rw [receiver,field]
      exact complete.mpr ⟨valid,rfl,rfl⟩
    | field ready get field arg escaped valid =>
      cases escaped_iff.mp escaped
      rw [invoke,ite_eq_left ready,Runs.bind_iff]
      refine ⟨_,_,conversion.mpr ⟨get,rfl⟩,?_⟩
      rw [receiver,field]
      exact Runs.bind_iff.mpr ⟨_,_,conversion.mpr ⟨arg,rfl⟩,complete.mpr ⟨valid,rfl,rfl⟩⟩

end JsProof.JSCert.Registered.HtmlCall
