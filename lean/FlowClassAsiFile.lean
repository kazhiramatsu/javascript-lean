import FlowClassAsiObserve

/-! Initial bindings, class definition, construction and assertions
    share one world. The source relation keeps both parser decisions
    and the final heap rather than comparing only success bits. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAsi.AsiFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open ClassProcess.ProcessFlow (Parts Matches)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

def realm (_ : Program) : World := SuperErrors.initial

def prepare : Start → Code Unit
  | .empty => .done ()
  | .object =>
    (ObjectBox.BoxFlow.record []).bind fun v =>
    .read fun t => .write (put t "obj" v) (.done ())
  | .array x y z =>
    .read fun h => .write (put h "x" (num x)) <|
    .read fun t => .write (put t "y" (num y)) <|
    (ObjectBox.BoxFlow.array [num z]).bind fun v =>
    .read fun w => .write (put w "z" v) (.done ())

theorem prepared (s : Start) :
    effect (prepare s) SuperErrors.initial = s.setup.map receipt := by
  cases s with
  | empty => rfl
  | object => rw [prepare,sequence,ObjectBox.BoxFlow.record_effect]; rfl
  | array x y z =>
    dsimp only [prepare,effect,Start.setup]
    rw [sequence,ObjectBox.BoxFlow.array_effect]
    cases ObjectBox.literalArray (put (put SuperErrors.initial "x" (num x)) "y" (num y)) [num z]
      <;> rfl

def compile (p : Program) : Code Unit :=
  (prepare p.before).bind fun _ =>
  (ClassProcess.ProcessFlow.run parts p.items).bind fun _ =>
  Flow.Series.compile query p.checks

theorem compiled (strict p) :
    effect (compile p) (realm p) = (p.run strict).map receipt := by
  rw [compile,realm,sequence,prepared,Program.run]
  cases p.before.setup with
  | none => rfl
  | some h =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ClassProcess.ProcessFlow.run_effect matches_runner]
    cases runner.run h p.items with
    | none => rfl
    | some pair => exact observations p.checks pair.2

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (realm p))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassAsi.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

end JsProof.Test262.ClassAsi.AsiFlow
