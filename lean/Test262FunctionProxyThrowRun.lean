import Test262FunctionProxyThrowRead

/-! The observable type derives from the retained proxy shape.
An object-valued trap result is a negative control with a successful
construction, even though revocation still took place. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionProxyThrow
open Objects Proxies
open ErrorRealm (Origin Fault Catch caught_iff wrong_realm)
open Proxies.Forward.Revocation (Store State created release revoke links cleared)
open ProxyForward (innerId handlerId targetId trapId otherId resultId objectProto functionProto)
open GeneratorMeta (key fn hidden str)
open ConstructorRealm (protoKey)

def Reply.fallsBack : Reply → Bool
  | .implicit | .null => true
  | .handle => false

theorem needs_realm (reply : Reply) :
    reply.fallsBack = true ↔ ∀ j, reply.value ≠ .object j := by
  cases reply with
  | implicit | null => exact ⟨fun _ j eq => (by cases eq),fun _ => rfl⟩
  | handle => exact ⟨fun eq => (by cases eq),fun no => (no resultId rfl).elim⟩

def functionType := ProxyCreate.Shape.constructor.typeOf
def actual : Fault := ⟨.caller,.typeError⟩

def check (p : Program) :=
  decide (functionType = Objects.Value.primitive (.text p.wanted)) &&
    (p.reply.fallsBack && decide (actual.identity = p.expected.identity))

structure Verified (p : Program) : Prop where
  shapePreserved : ∀ h, (capability h).2.shape (.proxy 0) = some .constructor
  capabilityRetained : ClassDefinition.Constructible (.proxy .ordinary)
  observed : functionType = Objects.Value.primitive (.text p.wanted)
  error : ∃ e, Failure p.site p.reply e ∧ Catch e p.expected

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨same,remaining⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fallback,identity⟩ := Bool.and_eq_true_iff.mp remaining
  exact ⟨fun h => (shape h).2.1,(shape .function).2.2.2,of_decide_eq_true same,
    actual,failure p.site ((needs_realm p.reply).mp fallback),
    caught_iff.mpr (ErrorRealm.rigid (of_decide_eq_true identity))⟩

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  refine ⟨verified,fun valid => ?_⟩
  obtain ⟨e,result,caught⟩ := valid.error
  have equal : actual = p.expected := (site_exact result).symm.trans (caught_iff.mp caught)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true valid.observed,
    Bool.and_eq_true_iff.mpr ⟨(needs_realm _).mpr result.nonObject,
      decide_eq_true (congrArg Fault.identity equal)⟩⟩

end JsProof.Test262.FunctionProxyThrow
