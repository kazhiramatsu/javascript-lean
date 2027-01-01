import FlowClassProcess
import FlowClassBoxCoerce
import Test262ClassShape

/-! Calculated names are converted before allocating each method.
    The function table grows only after DefineProperty succeeds.
    Getter/setter placement uses the partial descriptor of the kind. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassShape.ShapeFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow renaming Code → Instruction
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)

def resolve (name : Name) : Instruction Key :=
  (ObjectBox.BoxFlow.property (Flow.Coercion.methods Compound.conversion) name.value).bind fun
    | .normal k => .done k
    | _ => .blocked "abrupt method key"

theorem resolve_effect (name h) : effect (resolve name) h = name.resolve h := by
  rw [resolve,sequence,effect_of_implements
    (ObjectBox.BoxFlow.property_iff (Flow.Coercion.models machine _) _),Name.resolve]
  change _ = (CompoundAccess.toKey Compound.conversion h name.value >>= _)
  cases CompoundAccess.toKey Compound.conversion h name.value with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

abbrev Installer := Flow.Linear.Code Installing

def heap : Cell Installing World where
  get := Installing.heap
  put s h := {s with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def place (cls : Layout) (e : Member) : Installer Unit :=
  (heap.embed (resolve e.name)).bind fun k =>
  (heap.embed (ClassStatic.StaticFlow.allocate e.kind)).bind fun id =>
  (heap.embed (Flow.DescriptorEffect.apply .object (e.home cls) k (e.kind.request id))).bind fun
    | .normal _ =>
      .read fun s =>
      let fn : Function := ⟨id,e.home cls,e.kind,e.code⟩
      .write {s with functions := fn :: s.functions} (.done ())
    | _ => .blocked "failed class member definition"

theorem place_effect (cls e s) :
    effect (place cls e) s = (ClassShape.place cls s e).map receipt := by
  rw [place,sequence,Cell.embedded,resolve_effect,ClassShape.place]
  dsimp only [heap]
  cases e.name.resolve s.heap with
  | none => rfl
  | some found =>
    rcases found with ⟨k,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,Cell.embedded,ClassStatic.StaticFlow.allocate_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,heap,Member.prepare]
    rw [sequence,Cell.embedded,effect_of_implements (Flow.DescriptorEffect.apply_iff ..)]
    dsimp only [heap]
    cases Properties.applyOne .object (e.kind.allocate t).2 (e.home cls) k
        (e.kind.request (e.kind.allocate t).1) with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem installation (cls es s) :
    effect (Flow.Series.compile (place cls) es) s = (install cls s es).map receipt :=
  Flow.Linear.Commands.series (place_effect cls) (fun _ => rfl) (fun _ _ _ => rfl) s es

end JsProof.Test262.ClassShape.ShapeFlow
