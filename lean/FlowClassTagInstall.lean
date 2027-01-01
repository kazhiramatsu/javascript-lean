import FlowClassTagIterator

/-! Construct the descriptor object, perform ToPropertyDescriptor
    and require the returned target identity. A poisoned object's
    getter is installed now and executed only by a later read. -/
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

def define (target : ObjectId) (obj : V) : Code Unit :=
  .read fun h =>
  (Flow.DescriptorEffect.define .object attrs fire h.nodes.length
    (.object target) tagKey obj).bind fun
    | .normal (.object changed) => insist (decide (changed = target)) (.done ())
    | _ => .blocked "failed to define tag"

theorem defined (target obj h) :
    effect (define target obj) h = (do
      let (.normal (.object changed),t) ← Objects.Properties.defineProperty .object attrs h
        h.nodes.length (.object target) tagKey obj | none
      guard (decide (changed = target))
      return t).map receipt := by
  rw [define,effect,sequence,effect_of_implements
    (Flow.DescriptorEffect.define_iff (hooks := attrs) dispatch ..)]
  cases Objects.Properties.defineProperty .object attrs h h.nodes.length
    (.object target) tagKey obj with
  | none => rfl
  | some p =>
    rcases p with ⟨reply,t⟩
    cases reply with
    | normal value =>
      cases value with
      | object changed =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (changed = target) <;> rfl
      | _ => rfl
    | _ => rfl

def installTag (target : ObjectId) (config : Option Bool) (getter : Bool) (v : V) :
    Code Unit :=
  .read fun h =>
  insist (decide (link h target = .ordinary)) <|
  (create (spec config getter v)).bind (define target)

theorem installed (target config getter v h) :
    effect (installTag target config getter v) h = (install h target config getter v).map receipt := by
  rw [installTag,effect,install]
  apply allow
  intro _
  rw [sequence,create_effect]
  exact defined _ _ _

def poison : Code V :=
  (create ordinary).bind fun v =>
  (register (.getter .fail)).bind fun fn =>
  match v with
  | .object i => (installTag i none true (.object fn)).bind fun _ => .done v
  | _ => .blocked "missing poison receiver"

theorem poisoned_effect (h) : effect poison h = poisoned h := by
  rw [poison,sequence,create_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,register_effect]
  dsimp only [allocate,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,installed,poisoned]
  dsimp only [allocate]
  generalize install _ _ _ _ _ = r
  cases r <;> rfl

end JsProof.Test262.ObjectTag.TagFlow
