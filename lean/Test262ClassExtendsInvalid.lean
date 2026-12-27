import Test262ClassExtendsCount

/-!
Math.abs remains a non-constructor after a successful prototype
assignment. Only its own configurable data property is deleted. The
method identity and effects are threaded through all three callbacks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ObjectBox (Brand)

def mathRealm : World :=
  let (abs,h) := SuperErrors.initial.allocate (ObjectBox.functionObject 1)
  let (id,h) := h.allocate {prototype := some Brand.ordinary.prototype,properties :=
    [(key "abs",.data (.object abs) true false true)]}
  put h "Math" (.object id)

def absId (h : World) : Option ObjectId := do
  let .object id ← ObjectBox.lookup h "Math" | none
  let .object fn ← ObjectBox.read h id (key "abs") | none
  return fn

def mathOps (id : ObjectId) :=
  (Callable.nonConstructor .method).ops id Brand.function.prototype (ordinaryGet plain.calls)

theorem no_get_math (id : ObjectId) (h : World) :
    ClassDefinition.select (mathOps id) h (.object id) = some (.typeError,h) :=
  ClassDefinition.no_get (ClassDefinition.not_constructor .method) _ _ _ _

def Invalid.run (p : Invalid) : Option World := do
  let id ← absId mathRealm
  let h ← expect (mathOps id) mathRealm p.primitive p.first
  guard (decide (absId h = some id))
  let t ← expect (mathOps id) h (.object id) p.second
  guard (decide (absId t = some id))
  let w ← ClassDefault.putField t id "prototype" p.prototype
  guard (decide (absId w = some id))
  let u ← expect (mathOps id) w (.object id) p.last
  guard (decide (absId u = some id))
  let (.normal true,z) ← Deletion.remove u id (key "prototype") | none
  return z

def Invalid.Passed (p : Invalid) (z : World) :=
  ∃ id h t w u, absId mathRealm = some id ∧
    Rejected (mathOps id) mathRealm p.primitive p.first h ∧ absId h = some id ∧
    Rejected (mathOps id) h (.object id) p.second t ∧ absId t = some id ∧
    Objects.Set plain.calls t id (key "prototype") p.prototype (.object id) t.nodes.length
      (.normal true,w) ∧ absId w = some id ∧
    Rejected (mathOps id) w (.object id) p.last u ∧ absId u = some id ∧
    Deletion.Removed u id (key "prototype") (.normal true,z)

theorem invalid_iff {p : Invalid} {z : World} : p.run = some z ↔ p.Passed z := by
  constructor
  · intro ok
    obtain ⟨_,firstId,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,secondId,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    obtain ⟨_,thirdId,ok⟩ := unpack ok
    obtain ⟨_,assigned,ok⟩ := unpack ok
    obtain ⟨_,lastId,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    obtain ⟨_,cleanup,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,deleted,done⟩ := unpack ok
    cases tag with
    | normal value =>
      cases value <;> cases done
      exact ⟨_,_,_,_,_,firstId,expect_iff.mp first,of_decide_eq_true (guarded secondId),
        expect_iff.mp second,of_decide_eq_true (guarded thirdId),ClassDefault.field_iff.mp assigned,
        of_decide_eq_true (guarded lastId),expect_iff.mp last,of_decide_eq_true (guarded cleanup),
        Deletion.remove_iff.mp deleted⟩
    | _ => cases done
  · rintro ⟨_,_,_,_,_,firstId,first,secondId,second,thirdId,assigned,lastId,last,cleanup,deleted⟩
    unfold Invalid.run
    refine repack firstId (repack (expect_iff.mpr first) ?_)
    refine repack (by rw [decide_eq_true secondId];rfl) (repack (expect_iff.mpr second) ?_)
    refine repack (by rw [decide_eq_true thirdId];rfl) (repack (ClassDefault.field_iff.mpr assigned) ?_)
    refine repack (by rw [decide_eq_true lastId];rfl) (repack (expect_iff.mpr last) ?_)
    exact repack (by rw [decide_eq_true cleanup];rfl) (repack (Deletion.remove_iff.mpr deleted) rfl)
end JsProof.Test262.ClassExtends
