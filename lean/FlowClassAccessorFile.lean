import FlowClassAccessorObserve
import FlowClassAccessorJoin
import FlowClassAccessorResume

/-! The three key-generation paths all enter the same getter/setter
    dispatch. The loop allocates a second class in the first read's heap. -/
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

def repeatClass (p : Program) (a b : Text) : Code Unit :=
  emptyRecord.bind fun _ =>
  (iteration a p.getter.shared .getter).bind fun s =>
  (getter p s true).bind fun _ =>
  (iteration b p.setter .setter).bind (setter p)

theorem repeat_effect (p a b h) :
    effect (repeatClass p a b) h = (loops p h a b).map receipt := by
  rw [repeatClass,loops]
  refine then_value (empty_effect h) ?_
  refine then_cmd (iteration_effect ..) ?_
  intro s
  refine then_heap (getter_effect ..) ?_
  intro w
  exact then_cmd (iteration_effect b p.setter .setter w) (setter_effect p)

def compile (p : Program) : Code Unit :=
  match p.keys with
  | .concat _ x y => (concatenate x y p.getter.shared p.setter).bind (finishStage p)
  | .yielded decl x y =>
    (generator ⟨decl,p.getter.shared,p.setter⟩ x y).bind (finishStage p)
  | .loop x y => repeatClass p x y

theorem compiled (strict p) :
    effect (compile p) (initial p.keys) = (p.run strict).map receipt := by
  rw [compile,Program.run]
  cases p.keys with
  | concat => exact then_cmd (concatenate_effect ..) (finish_effect p)
  | yielded => exact then_cmd (generator_effect ..) (finish_effect p)
  | loop => exact repeat_effect ..

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (initial p.keys))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassAccessorKeys.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

end JsProof.Test262.ClassAccessorKeys.AccessorFlow
