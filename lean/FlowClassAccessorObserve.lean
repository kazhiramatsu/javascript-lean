import FlowClassAccessorHandle

/-! Getter and setter observations follow the actual internal methods.
    The loop stores and reloads a binding. The direct route consumes the
    returned value without installing that temporary binding. -/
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

def checkValue (loop : Bool) (v : V) (expected : Text) : Code Unit :=
  .read fun h =>
  .write (capture loop h v) <|
  .read fun t =>
  fetch (if loop then ObjectBox.lookup t "value" else some v) fun seen =>
  insist (decide (seen = literal expected)) (.done ())

def getter (p : Program) (s : Stage) (loop : Bool) : Code Unit :=
  (inspect s p.read.site .getter).bind fun _ =>
  (read p s p.read.site).bind fun
    | .normal v => checkValue loop v p.read.text
    | _ => .blocked "getter failed"

theorem getter_effect (p s loop) :
    effect (getter p s loop) s.heap = (observe p s loop).map receipt := by
  rw [getter,sequence,inspect_effect,observe]
  cases hit : handle s p.read.site .getter with
  | none => rfl
  | some fn =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,save]
    rw [sequence,read_effect p hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [checkValue,effect,effect,effect]
    cases if loop then ObjectBox.lookup (capture loop s.heap (literal p.getter.result)) "value"
        else some (literal p.getter.result) with
    | none => rfl
    | some v =>
      dsimp only [fetch,Option.bind_some]
      cases decide (v = literal p.read.text) <;> rfl

def setter (p : Program) (s : Stage) : Code Unit :=
  (inspect s p.write.site .setter).bind fun _ =>
  (write p s p.write.site (literal p.write.text)).bind fun
    | .normal true =>
      .read fun h =>
      fetch (ObjectBox.lookup h p.keys.slot) fun v =>
      insist (decide (v = literal p.saved)) (.done ())
    | _ => .blocked "setter failed"

theorem setter_effect (p s) :
    effect (setter p s) s.heap = (assign p s).map receipt := by
  rw [setter,sequence,inspect_effect,assign]
  cases hit : handle s p.write.site .setter with
  | none => rfl
  | some fn =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,save]
    rw [sequence,write_effect p _ hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases ObjectBox.lookup (ObjectBox.put s.heap p.keys.slot (literal p.write.text)) p.keys.slot with
    | none => rfl
    | some v =>
      dsimp only [fetch,Option.bind_some]
      cases decide (v = literal p.saved) <;> rfl

def finishStage (p : Program) (s : Stage) : Code Unit :=
  (getter p s false).bind fun _ => .read fun t => setter p (s.change t)

theorem finish_effect (p s) :
    effect (finishStage p s) s.heap = (finish p s).map receipt := by
  rw [finishStage,finish]
  refine then_heap (getter_effect p s false) ?_
  exact fun t => setter_effect p (s.change t)

end JsProof.Test262.ClassAccessorKeys.AccessorFlow
