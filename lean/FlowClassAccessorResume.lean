import FlowClassAccessorStage

/-! A resume has one saved phase in addition to its visible reply.
    All intermediate heaps agree with the saved closure registry. -/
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

def heap : Phase → World
  | .initial h => h
  | .getter s | .setter s | .completed s => s.heap

def resume (d : Driver) (v : V) : Phase → Code (Reply × Phase)
  | .initial _ => (beginClass (className d.declaration)).bind fun s =>
      .done (pause,.getter s)
  | .getter s => (add s d.getStatic .getter v).bind fun u =>
      .done (pause,.setter u)
  | .setter u => (add u d.setStatic .setter v).bind fun t =>
      (publish t).bind fun out => .done (finished,.completed out)
  | .completed t => .done (finished,.completed t)

def saved (pair : Reply × Phase) := heap pair.2

theorem resume_effect (d v ph) :
    effect (resume d v ph) (heap ph) = (d.next v ph).map (save saved) := by
  cases ph with
  | initial h =>
    rw [resume,heap,sequence,begin_effect,Driver.next]
    cases start (className d.declaration) h <;> rfl
  | getter s =>
    rw [resume,heap,sequence,add_effect,Driver.next]
    cases install s d.getStatic .getter v <;> rfl
  | setter s =>
    rw [resume,heap,sequence,add_effect,Driver.next]
    cases install s d.setStatic .setter v <;> rfl
  | completed => rfl

theorem stepped {d v ph reply last} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (resume d v ph) (heap ph))
      (Flow.VM.start (.done (reply,last)) (heap last)) ↔ Resume d v ph reply last := by
  rw [Flow.Linear.trace_iff,resume_effect,← resume_iff]
  cases d.next v ph with
  | none => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
  | some pair => exact ⟨(fun e => by cases e; rfl),fun e => by cases e; rfl⟩

def generator (d : Driver) (x y : Text) : Code Stage :=
  .read fun h =>
  (resume d .undef (.initial h)).bind fun first =>
  (resume d (literal x) first.2).bind fun second =>
  (resume d (literal y) second.2).bind fun
    | (_,.completed t) => .done t
    | _ => .blocked "generator did not complete"

theorem generator_effect (d x y h) :
    effect (generator d x y) h = (d.run h x y).map (save Stage.heap) := by
  rw [generator,effect,Driver.run]
  refine then_map (resume_effect d .undef (.initial h)) ?_
  intro first
  refine then_map (resume_effect d (literal x) first.2) ?_
  rintro ⟨_,ph⟩
  dsimp only [saved]
  rw [sequence,resume_effect]
  cases d.next (literal y) ph with
  | none => rfl
  | some p => rcases p with ⟨_,_|_|_|_⟩ <;> rfl

end JsProof.Test262.ClassAccessorKeys.AccessorFlow
