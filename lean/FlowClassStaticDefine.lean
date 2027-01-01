import FlowClassHeritageBuild
import FlowClassSeries
import FlowLinearIsolate
import Test262ClassStatic

/-! Evaluate the name before allocating a function. Store its body
    without executing the getter. Define the descriptor with the
    partial accessor fields specified by the class element. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassStatic.StaticFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq Cell)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.Properties (Fields)
open Flow.Linear.Commands (receipt)
open SuperMethod.MethodFlow renaming Code → Instruction

abbrev Script := Flow.Linear.Code StateAfter

def heap : Cell StateAfter World where
  get := StateAfter.heap
  put s h := {s with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def blank (name : String) : Instruction Layout :=
  ClassBuild.BuildFlow.build name ordinaryParent

theorem blank_effect (name h) :
    effect (blank name) h = ClassStatic.blank h name :=
  ClassBuild.BuildFlow.build_effect ..

def allocate (k : Kind) : Instruction ObjectId :=
  if k = .generator then
    (make {prototype := some Brand.ordinary.prototype}).bind fun proto =>
    make ((ObjectBox.functionObject 0).put (key "prototype")
      (.data (.object proto) true false false))
  else make (ObjectBox.functionObject k.arity)

theorem allocate_effect (k h) : effect (allocate k) h = some (k.allocate h) := by
  rw [allocate,Kind.allocate]
  by_cases yes : k = .generator
  · rw [ite_eq_left yes,ite_eq_left yes]; rfl
  · rw [ite_eq_right yes,ite_eq_right yes]; rfl

def prepare : Body → Script Fields
  | .field v => .done (.full (.fresh v))
  | .fn k code =>
    (heap.embed (allocate k)).bind fun id =>
    .read fun s =>
    .write {s with functions := ⟨id,k,code⟩ :: s.functions} (.done (k.request id))

theorem prepared (body s) :
    effect (prepare body) s = some (Body.prepare s body) := by
  cases body with
  | field _ => rfl
  | fn k code =>
    rw [prepare,sequence,Cell.embedded,allocate_effect,Body.prepare]
    dsimp only [heap]
    cases Kind.allocate s.heap k <;> rfl

def define (id : ObjectId) (el : Element) : Script (Objects.Completion V) :=
  .read fun s =>
  fetch (el.name.resolve s.heap) fun k =>
  (prepare el.body).bind fun fields =>
    heap.embed (Flow.DescriptorEffect.apply .object id k fields)

theorem define_effect (id el s) :
    effect (define id el) s = ClassStatic.define s id el := by
  rw [define,effect,ClassStatic.define]
  cases el.name.resolve s.heap with
  | none => rfl
  | some k =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,prepared]
    cases el.body.prepare s with
    | mk fields next =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Cell.embedded,effect_of_implements (Flow.DescriptorEffect.apply_iff ..)]
      dsimp only [heap]
      cases Objects.Properties.applyOne .object next.heap id k fields <;> rfl

theorem define_trace {s t id el out} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (define id el) s)
      (Flow.VM.start (.done out) t) ↔ Defines s id el out t := by
  rw [Flow.Linear.trace_iff,define_effect,ClassStatic.define_iff]

end JsProof.Test262.ClassStatic.StaticFlow
