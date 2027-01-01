import FlowTypedArrayVisits
import FlowLinearOptional
import Test262TypedArrayInheritance

/-!
Use the same projected address space as the ordinary-object model.
Read the prototype slot for getPrototypeOf. The hasOwnProperty step
inspects the local descriptor and never computes a property value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayInheritanceComposition
open Objects TypedArrays TypedArrayFamily TypedArrayInheritance Flow.Linear
open TypedArrayProperties (propertyKey)
open DataViewFlow (Trace)
variable {kind : Element} {s r : Side} {key : TypedArrayBrands.Member} {cb : Callback}
  {d : Descriptor} {alias : Option Subject} {f : Features} {enabled : Bool} {family : Family}
  {pr : TypedArrayInheritance.Program} {strict : Bool}


def prototype (kind : Element) (s r : Side) (k : TypedArrayBrands.Member) : Code Unit Unit :=
  let h := projection kind s k
  fetch (h.node (address s kind)) fun o =>
    Flow.Linear.require (o.prototype = some r.parent) (.done ())

theorem prototype_iff :
    Trace (prototype kind s r key) () () () ↔
      (holderNode kind s key).prototype = some r.parent := by
  rw [Trace,Flow.VM.execution_iff,prototype]
  dsimp only
  rw [holder_node,fetch,require_iff]
  exact and_iff_left .done

theorem prototype_uniform :
    Trace (prototype kind s r key) () () () ↔
      ∀ k, (holderNode kind s k).prototype = some r.parent := by
  rw [prototype_iff,prototype_link]
  exact ⟨fun eq k => (prototype_link _ _ _).trans eq, fun all =>
    (prototype_link _ _ _).symm.trans (all key)⟩

def owns (kind : Element) (a : Subject) (present : Bool) : Code Unit Unit :=
  let h := projection kind a.side a.key
  fetch (h.node (address a.side kind)) fun o =>
    Flow.Linear.require ((o.own (propertyKey a.key)).isSome = present) (.done ())

theorem owns_iff {a : Subject} {present : Bool} :
    Trace (owns kind a present) () () () ↔ (field a.side a.key).isSome = present := by
  rw [Trace,Flow.VM.execution_iff,owns]
  dsimp only
  rw [holder_node,fetch,require_iff,own_key,presence]
  exact and_iff_left .done

end JsProof.Test262.TypedArrayInheritanceComposition
