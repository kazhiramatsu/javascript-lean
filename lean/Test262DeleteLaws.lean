import Test262DeleteRun

/-!
For every accepted super setup, distinguish the earlier uninitialized
receiver check from the no-conversion rule, and distinguish genuine
ReferenceError instances from the poisoned constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (constant require_eq)
open CompoundEnv (referenceError referenceMatch)
open AssignmentProperty (Layout declare)

variable {plan : Plan} {strict : Bool}

theorem unbound_stops (ready : beforeSuper = some plan) :
    ObjectBox.lookup plan.start thisName = none ∧
    plan.run = some (.throwValue (referenceError plan.start).1,(referenceError plan.start).2) := by
  unfold beforeSuper at ready
  obtain ⟨_,none_,done⟩ := unpack ready
  cases done
  have fresh := of_decide_eq_true (guarded none_)
  exact ⟨fresh,no_this_before_key fresh _ _ _⟩

theorem initialized_stops {home : ObjectId} {h : World} {o : Object} {v raw : V}
    (this : ObjectBox.lookup h thisName = some v) (found : h.node home = some o) :
    (parentPlan true h home current (constant raw)).run =
      some (.throwValue (referenceError h).1,(referenceError h).2) := by
  apply Deletion.before_conversion (receiver := current) (index := constant raw)
    (hooks := hooks CompoundAccess.plain) (strict := true) (h := h) (t := h) (self := v) _ rfl found
  rw [current,this]

theorem null_is_not_type {home : ObjectId} {h : World} {o : Object}
    (found : h.node home = some o) (absent : o.prototype = none) (v raw : V) :
    Deletion.superRef (E := Unit) home (constant v) (constant raw) h =
      some (.normal (.inherited (.primitive .null) raw v),h) ∧
    (parentPlan strict h home (constant v) (constant raw)).run ≠ some (.typeError,h) := by
  refine ⟨Deletion.normal_super.mpr ⟨h,o,rfl,rfl,found,?_⟩,?_⟩
  · rw [absent];rfl
  · rw [parent_result found]
    intro impossible
    cases impossible

theorem before_poison {home : ObjectId} {h : World} {o : Object} {v raw : V}
    (found : h.node home = some o) (a b : Hooks State) :
    (parentPlan strict h home (constant v) (constant raw) a).run =
      (parentPlan strict h home (constant v) (constant raw) b).run := by
  rw [parent_result found,parent_result found]

theorem reference_identity {h : World} {v : V}
    (ok : accepts .reference (.throwValue v) h = true) :
    ∃ id, v = .object id ∧ ObjectBox.read h id (key "constructor") = some (.object CompoundEnv.ctor) := by
  cases v <;> try cases ok
  exact ⟨_,rfl,of_decide_eq_true ok⟩
end JsProof.Test262.Delete
