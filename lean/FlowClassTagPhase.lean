import FlowClassTagTerm
import FlowClassCommandAfter

/-! Writes and deletes require success. The ordinary attribute
    path converts the descriptor. The proxy and getter paths record
    exceptions on their actual post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def set (i : ObjectId) (v : V) : Code Unit :=
  .read fun u =>
  (Flow.OrdinaryAccess.set fire i tagKey v (.object i) u.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed assignment"

theorem set_effect (i v u) : effect (set i v) u =
    (do
      let (.normal true,r) ← Objects.set call u i tagKey v (.object i) u.nodes.length | none
      return r).map receipt := by
  rw [set,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff dispatch ..)]
  cases Objects.set call u i tagKey v (.object i) u.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def erase (i : ObjectId) : Code Unit :=
  (Flow.OrdinaryAccess.remove i tagKey).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed deletion"

theorem erase_effect (i t) : effect (erase i) t =
    (do
      let (.normal true,u) ← Test262.Properties.delete t i tagKey | none
      return u).map receipt := by
  rw [erase,sequence,effect_of_implements (Flow.OrdinaryAccess.remove_iff ..)]
  cases Test262.Properties.delete t i tagKey with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def action : Command → Code Unit
  | .declare false _ none => .done ()
  | .declare true x none => save x .undef true
  | .declare isLet x (some expr) => (expression expr).bind fun v => save x v isLet
  | .assign x rhs => (expression rhs).bind fun v => save x v
  | .install base cfg a => (slot base).bind fun i => attributeAt i cfg a
  | .put base rhs => (slot base).bind fun i => (expression rhs).bind (set i)
  | .remove base => (slot base).bind erase
  | .revoke x => release x
  | .same x y => (term x).bind fun a => (term y).bind fun b =>
    insist (Test262.Properties.same a b) (note (.same a b))
  | .throws test a => (invokeTag a).bind fun r =>
    .read fun t => insist (matchesError test t r) (note (.caught test))

theorem action_effect (c h) : effect (action c) h = (phase h c).map receipt := by
  cases c with
  | declare isLet x init =>
    cases init with
    | none =>
      cases isLet with
      | false => rfl
      | true => exact saved x .undef true h
    | some expr =>
      rw [action,phase]
      apply value (evaluated expr h)
      exact fun v t => saved x v isLet t
  | assign x rhs =>
    rw [action,phase]
    apply value (evaluated rhs h)
    exact fun v t => saved x v false t
  | install base cfg a =>
    rw [action,phase]
    apply value (slot_effect base h)
    exact fun i t => attribute_effect i cfg a t
  | put base rhs =>
    rw [action,phase]
    apply value (slot_effect base h)
    intro i t
    apply value (evaluated rhs t)
    exact set_effect i
  | remove base =>
    rw [action,phase]
    apply value (slot_effect base h)
    exact erase_effect
  | revoke x => exact released x h
  | same x y =>
    rw [action,phase]
    apply value (term_effect x h)
    intro a t
    apply value (term_effect y t)
    intro b u
    apply allow
    exact fun _ => rfl
  | throws test a =>
    rw [action,phase]
    apply value (invoke_effect a h)
    intro r t
    rw [effect]
    apply allow
    exact fun _ => rfl

end JsProof.Test262.ObjectTag.TagFlow
