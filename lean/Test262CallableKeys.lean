import ObjectCallableKeysHeap
import Test262ComputedAsyncKeys

/-!
Connect the exact-source branch of Function.prototype.toString to
the class and object literal property-name evaluator. The fallback
branch remains a separate host-parametric theorem.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.ComputedAsync
open Objects Objects.CallableKeys
open Classes.WithComputed (Global SourceFunction Expression safeKey referenceKey)

theorem host_key (g : Global) (f : SourceFunction) (host : Host) (i : ObjectId)
    (src : host.source i = some f.spelling) (visible : host.available i = true)
    (usable : safeKey f.spelling = true) :
    Converted host i (.string f.spelling) ∧
    AsyncSourceText.stringify (.literal f.spelling) = some f.spelling ∧
    Expression.eval g (.functionKey f) = some (.text f.spelling,g) ∧
    ∀ explicit, referenceKey (.text f.spelling) explicit = some (host.key i) := by
  obtain ⟨render,eval,key⟩ := source_key g f
  have conversion : Converted host i (.string f.spelling) := .visible src visible
  refine ⟨conversion,render,eval,?_⟩
  intro explicit
  rw [key explicit,Converted.iff.mp conversion,Classes.WithComputed.keyOf]
  change (if safeKey f.spelling then some (Key.string f.spelling) else none) = _
  rw [ite_eq_left usable]

theorem visible_collision {host : Host} {i j : ObjectId} {f g : SourceFunction}
    (src : host.source i = some f.spelling) (other : host.source j = some g.spelling)
    (firstShown : host.available i = true) (secondShown : host.available j = true)
    (proto : Option ObjectId) (x y : Objects.Value) :
    (pair proto (host.key i) (host.key j) x y).creationOrder.length = 1 ↔
      f.spelling = g.spelling :=
  (collision_iff ..).trans (visible_iff src other firstShown secondShown)

end JsProof.Test262.ComputedAsync
