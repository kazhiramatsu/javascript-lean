import Test262AnnexHtml
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Run the two possible conversions at their observation sites. Each can
use arbitrary client effects and deliver an abrupt completion. A failed
coercibility check prevents either conversion from being requested.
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

abbrev Convert (W Q R : Type) := Event → AnnexHtml.Input → Plan W Q R AnnexHtml.Outcome

variable {convert : Convert W Q R}

def finish (events : List Event) (output : Text) : Plan W Q R ResultTrace :=
  if fits output then .done ⟨events,.normal output⟩ else .blocked "Unrepresentable string result."

def fieldResult (m : Method) (content : Text) (name : String) :
    AnnexHtml.Outcome → Plan W Q R ResultTrace
  | .abrupt e => .done ⟨both,.abrupt e⟩
  | .normal text => finish both (markup m.tag content (some (name,escape text)))

def receiver (convert : Convert W Q R) (m : Method) (v : AnnexHtml.Input) :
    AnnexHtml.Outcome → Plan W Q R ResultTrace
  | .abrupt e => .done ⟨first,.abrupt e⟩
  | .normal text => match m.fieldName with
    | none => finish first (markup m.tag text none)
    | some name => (convert .stringifyValue v).bind (fieldResult m text name)

def invoke (convert : Convert W Q R) (m : Method) (r v : AnnexHtml.Input) : Plan W Q R ResultTrace :=
  if coercible r then (convert .stringifyThis r).bind (receiver convert m v)
  else .done ⟨required,.abrupt .type⟩

theorem complete {events : List Event} : Runs sys (finish events x) s z t ↔
    Text.Representable x ∧ z = ⟨events,.normal x⟩ ∧ s = t := by
  rw [finish,← fits_iff]
  cases fits x with
  | false => exact ⟨fun r => (by cases r),fun h => (by cases h.1)⟩
  | true =>
    rw [ite_eq_left rfl,Runs.done_iff]
    exact ⟨fun ⟨a,b⟩ => ⟨rfl,a.symm,b⟩,fun ⟨_,a,b⟩ => ⟨a.symm,b⟩⟩

theorem rejected (bad : coercible r = false) :
    Runs sys (invoke convert m r v) s z t ↔ z = ⟨required,.abrupt .type⟩ ∧ s = t := by
  rw [invoke,bad]
  exact Runs.done_iff.trans (and_congr eq_comm Iff.rfl)

theorem receiver_error (ready : coercible r = true)
    (fail : Runs sys (convert .stringifyThis r) s (.abrupt e) t) :
    Runs sys (invoke convert m r v) s ⟨first,.abrupt e⟩ t := by
  rw [invoke,ite_eq_left ready]
  exact Runs.bind_iff.mpr ⟨_,_,fail,.done⟩

theorem no_attribute (plain : m.fieldName = none) (v w : AnnexHtml.Input) :
    ∀ result, receiver convert m v result = receiver convert m w result := by
  intro result
  cases result with
  | abrupt => rfl
  | normal => rw [receiver,receiver,plain]

theorem attribute_error (ready : coercible r = true) (attr : m.fieldName = some name)
    (left : Runs sys (convert .stringifyThis r) s (.normal x) t)
    (right : Runs sys (convert .stringifyValue v) t (.abrupt e) u) :
    Runs sys (invoke convert m r v) s ⟨both,.abrupt e⟩ u := by
  rw [invoke,ite_eq_left ready,Runs.bind_iff]
  refine ⟨_,_,left,?_⟩
  rw [receiver,attr]
  exact Runs.bind_iff.mpr ⟨_,_,right,.done⟩

end JsProof.JSCert.Registered.HtmlCall
