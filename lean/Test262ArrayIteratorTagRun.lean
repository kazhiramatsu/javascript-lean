import Test262ArrayIteratorTagFacts

/-! An assertion's first operand is a supplied String, compared against
the result of the second operand by SameValue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayIteratorTag
open Objects
open ArrayIterator (tag)
open StringScripts (getter)
open Values (Text)

inductive Program where
  | tag (s : Text)
  | rendered (s : Text)
  deriving Lean.ToExpr

def check : Program → Bool
  | .tag s => decide (s = tag)
  | .rendered s => decide (Objects.Value.primitive (.text s) = Tagging.surround tag)

inductive Verified : Program → Prop where
  | direct : ArrayIterator.Created c →
      Lineage.objectGet StringCreation.boxes heap (.object instanceId) =
        some (.normal (.object owner),heap) →
      Get getter heap owner Tagging.tagKey (.object owner) 1
        (.normal (.primitive (.text s)),heap) → Verified (.tag s)
  | rendered : ArrayIterator.Created c →
      Get getter heap 0 Conversion.toStringKey (.object 0) 3 (.normal (.object 3),heap) →
      Get getter heap 3 (PrimitiveHome.key "call") (.object 3) 3
        (.normal (.object c.kind.callId),heap) →
      Get getter heap instanceId Tagging.tagKey (.object instanceId) 3 (.normal value,heap) →
      Tagging.Describes operations heap (.object instanceId)
        (.normal (.primitive (.text s)),heap) → Verified (.rendered s)

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | tag s =>
    rw [check,decide_eq_true_eq] at ok
    subst s
    exact .direct (ArrayIterator.created _) direct.1 direct.2
  | rendered s =>
    rw [check,decide_eq_true_eq] at ok
    obtain ⟨fn,call,_,run⟩ := borrowed
    exact .rendered (ArrayIterator.created _) fn call inherited.2 (by rw [ok];exact run)

end JsProof.Test262.ArrayIteratorTag
