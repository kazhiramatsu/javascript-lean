import FlowClassHeritageBuild
import FlowClassBoxLiteral
import Test262ClassOverrideRealm

/-! Generate a function and its prototype as distinct objects.
    Reify the requested fields and run the full Object.defineProperty
    pipeline for accessor installation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassBuild.BuildFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ObjectBox.BoxFlow (record record_effect)

def generated (v : V) : Code ObjectId :=
  .read fun h =>
  let id := h.nodes.length
  let fn := (ObjectBox.functionObject 0).put (key "prototype")
    (.data (.object (id+1)) true false false)
  (make fn).bind fun i =>
  (make {prototype := some Brand.ordinary.prototype, properties := [(key "constructor",.data (.object i) true false true)]}).bind fun _ =>
  .read fun u =>
  .write {u with extra := {u.extra with functions := (i,v) :: u.extra.functions}} (.done i)

theorem generated_effect (v h) :
    effect (generated v) h = some (h.nodes.length,(ObjectBox.generated h v).2) := rfl

theorem generated_shape (h v) :
    ObjectBox.generated h v = (.object h.nodes.length,(ObjectBox.generated h v).2) := rfl

def accessor (id : ObjectId) (k : Key) (pairs : List (Key × V)) : Code Unit :=
  (record pairs).bind fun obj =>
  .read fun t =>
  (Flow.DescriptorEffect.define .object ClassOverride.descriptorHooks noCalls
    t.nodes.length (.object id) k obj).bind fun
    | .normal (.object result) => insist (decide (id = result)) (.done ())
    | _ => .blocked "failed accessor installation"

theorem accessor_effect (id k pairs h) :
    effect (accessor id k pairs) h = (do
      let (obj,t) := ObjectBox.literalObject h pairs
      let (.normal (.object result),w) ← Objects.Properties.defineProperty .object
        ClassOverride.descriptorHooks t t.nodes.length (.object id) k obj | none
      guard (decide (id = result))
      return ((),w)) := by
  rw [accessor,sequence,record_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
  rw [sequence,effect_of_implements
    (Flow.DescriptorEffect.define_iff (hooks := ClassOverride.descriptorHooks) no_calls ..)]
  let (obj,t) := ObjectBox.literalObject h pairs
  dsimp only
  cases Objects.Properties.defineProperty .object ClassOverride.descriptorHooks
      t t.nodes.length (.object id) k obj with
  | none => rfl
  | some pair =>
    rcases pair with ⟨status,w⟩
    cases status with
    | normal v =>
      cases v with
      | object result =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (id = result) <;> rfl
      | _ => rfl
    | _ => rfl

end JsProof.Test262.ClassBuild.BuildFlow
