import FlowClassSortOrdinary

/-! Allocate each closure at a distinct heap identity and extend
    the table before publishing the new accessor or comparator binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

abbrev Program := Flow.Linear.Code World

def heap : Flow.Linear.Cell World Realm where
  get := World.heap
  put w t := {w with heap := t}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def allocate (body : Closure) (arity : Nat) : Program ObjectId :=
  emit fun w => register w body arity

def comparator (name : String) (direction : Option Bool) : Program Unit :=
  .read fun w => insist (SearchEffects.lookup w.heap name).isNone <|
    let body := match direction with
      | some descending => Closure.difference descending
      | none => .ties
    (allocate body 2).bind fun fn => .read fun t =>
      .write {t with heap := SearchEffects.bindName t.heap name (.object fn)} (.done ())

theorem comparator_effect (name d w) :
    effect (comparator name d) w = (bindComparator w name d).map receipt := by
  rw [comparator.eq_def,effect,bindComparator.eq_def]
  apply allow
  intro _
  rfl

def registerSetter (old : Option Descriptor) (hook : Hook) : Program (Option ObjectId) :=
  match hook.after with
  | none => .done (SearchEffects.previousSetter old)
  | some (actions,e) => (allocate (.setter actions e) 1).bind fun id => .done (some id)

def install (i : ObjectId) (o : Object) (k : Key) (hook : Hook) (isArray : Bool) : Program Unit :=
  let old := o.own k
  insist ((old.map Descriptor.configurable).getD o.extensible) <|
  (allocate (.getter hook.before hook.result) 0).bind fun g =>
  (registerSetter old hook).bind fun s =>
    let d := Descriptor.accessor (some g) s (old.any Descriptor.enumerable)
      (old.any Descriptor.configurable)
    fetch (SearchEffects.updated o k d isArray) fun fresh =>
      .read fun ready => .write {ready with heap := ready.heap.setNode i fresh} (.done ())

def accessor (base : Term) (k : Key) (hook : Hook) : Program Unit :=
  (heap.embed (setup base)).bind fun i => .read fun w =>
    let branded := ArrayScripts.isArray (SearchEffects.project w.heap) i
    insist (branded || SearchEffects.ordinary w.heap i || i == ArrayScripts.objectProto) <|
    fetch (w.heap.node i) fun o => install i o k hook branded

theorem accessor_effect (base k hook w) :
    effect (accessor base k hook) w = (bindHook w base k hook).map receipt := by
  rw [accessor,sequence,Flow.Linear.Cell.embedded,show heap.get w = w.heap from rfl,
    setup_effect,bindHook]
  cases invokeSetup w.heap base with
  | none => rfl
  | some p =>
    obtain ⟨i,t⟩ := p
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
    apply allow
    intro _
    apply found
    intro o
    rw [install]
    apply allow
    intro _
    dsimp only [allocate,emit,Flow.Plan.bind,effect,registerSetter]
    cases hook.after with
    | none =>
      apply found
      intro _
      rfl
    | some p =>
      obtain ⟨actions,failure⟩ := p
      dsimp only [allocate,emit,Flow.Plan.bind,effect]
      apply found
      intro _
      rfl

end JsProof.Test262.SortScripts.SortFlow
