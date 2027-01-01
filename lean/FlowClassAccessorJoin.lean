import FlowClassAccessorStage

/-! The computed expression publishes its string to a local binding
    before definition. The for-loop version instead computes membership
    on an independently allocated object with a null prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAccessorKeys.AccessorFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq)
open SuperMethod.MethodFlow (Code Answer Dispatcher)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Framed (save then_map then_cmd then_heap then_value)
open ClassStatic (StateAfter Kind)
open ClassStatic.StaticFlow (blank blank_effect)

def saveKey (entry : Join) (s : Stage) : Code Stage :=
  .write (entry.save s).heap (.done (entry.save s))

def concatenate (a b : Join) (g v : Bool) : Code Stage :=
  (beginClass "C").bind fun s =>
  (saveKey a s).bind fun before =>
  (add before g .getter a.value).bind fun u =>
  (saveKey b u).bind fun after =>
  (add after v .setter b.value).bind publish

theorem concatenate_effect (a b g v h) :
    effect (concatenate a b g v) h = (joined a b g v h).map (save Stage.heap) := by
  rw [concatenate,joined]
  refine then_map (begin_effect "C" h) ?_
  intro s
  refine then_value (show effect (saveKey a s) s.heap =
    some (a.save s,(a.save s).heap) from rfl) ?_
  refine then_map (add_effect _ _ _ _) ?_
  intro u
  refine then_value (show effect (saveKey b u) u.heap =
    some (b.save u,(b.save u).heap) from rfl) ?_
  refine then_map (add_effect _ _ _ _) ?_
  exact fun _ => rfl

def emptyRecord : Code Unit :=
  (SuperMethod.MethodFlow.make {prototype := none}).bind fun id =>
  .read fun h =>
  .write (ObjectBox.put h "empty" (.object id)) (.done ())

theorem empty_effect (h) : effect emptyRecord h = some ((),empty h) := by rfl

def contains (label : Text) : Code V :=
  .read fun h =>
  fetch (ObjectBox.lookup h "empty") fun
    | .object id =>
      (Flow.OrdinaryAccess.lookup id (.string label) h.nodes.length).bind fun hit =>
        .done (GeneratorMeta.flag hit.isSome)
    | _ => .blocked "expected an object for in"

theorem contains_effect (label h) :
    effect (contains label) h = (member h label).map (save (fun _ => h)) := by
  rw [contains,effect,member]
  cases ObjectBox.lookup h "empty" with
  | none => rfl
  | some v =>
    cases v with
    | object id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
      cases search h id (.string label) h.nodes.length <;> rfl
    | _ => rfl

def iteration (label : Text) (shared : Bool) (kind : ClassStatic.Kind) : Code Stage :=
  (beginClass "C").bind fun s =>
  (contains label).bind fun v =>
  (add s shared kind v).bind publish

theorem iteration_effect (label shared kind h) :
    effect (iteration label shared kind) h =
      (one h label shared kind).map (save Stage.heap) := by
  rw [iteration,one]
  refine then_map (begin_effect "C" h) ?_
  intro s
  refine then_map (contains_effect label _) ?_
  intro v
  refine then_map (add_effect _ _ _ _) ?_
  exact fun _ => rfl

end JsProof.Test262.ClassAccessorKeys.AccessorFlow
