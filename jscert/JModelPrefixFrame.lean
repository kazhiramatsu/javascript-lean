import JModelPrefixInvocation
import FlowObjectAccept

/-!
Rebase a normal primitive call on any heap with the same primitive
codec. Even if the realm implements arbitrary object conversion hooks,
the primitive operands never call them or mutate a slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)
open Objects (Heap)
open Flow (Plan Runs System)

variable {S T Q R : Type} {ops : Objects.Strings.Ops S} {other : Objects.Strings.Ops T}
  {h t : Heap S} {p : Policy} {k : NumericPrefix.Op} {a b : Datum} {y : Number}

theorem rebase (eq : other.codec = ops.codec)
    (ok : Invoked ops p k h (.primitive a) (.primitive b) (.normal y,t)) (u : Heap T) :
    Invoked other p k u (.primitive a) (.primitive b) (.normal y,u) := by
  cases ok with
  | resume text sub =>
    cases text with
    | value first converted =>
      cases first
      refine .resume (.value rfl (eq ▸ converted)) ?_
      cases sub with
      | floating f => exact .floating f
      | integer radix parsed =>
        cases radix with
        | value second rad =>
          cases second
          exact .integer (.value rfl (eq ▸ rad)) parsed

def call (ops : Objects.Strings.Ops S) (p : Policy) (c : NumericPrefix.Call) :
    Plan (Heap S) Q R Number :=
  Flow.ObjectEffect.normal
    (invokePlan (Flow.Coercion.methods ops.conversion) ops p c.op
      (.primitive c.value) (.primitive c.r)) .done

variable {sys : System (Heap S) Q R} {c : NumericPrefix.Call}

theorem call_iff (same : ops.codec = flat.codec) :
    Runs sys (call ops p c) h y t ↔ c.Effect p y ∧ h = t := by
  rw [call,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,run,done⟩
    cases done
    have ok := (executed (Flow.Coercion.models sys ops.conversion)).mp run
    exact ⟨rebase same.symm ok empty,(normalized ok).symm⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,_,(executed (Flow.Coercion.models sys ops.conversion)).mpr (rebase same ok h),.done⟩

end JsProof.JSCert.Registered.NumberPrefix
