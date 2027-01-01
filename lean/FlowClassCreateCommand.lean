import FlowClassCreateVisits
import FlowClassCreateEdit

/-! Each command is expanded separately. Preparatory declarations
    precede expression evaluation. A callback outside the supported
    language sets the invalid flag and cannot discharge an assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

def reserve (x : String) : Code Unit :=
  .read fun h =>
  insist (h.extra.lookup x).isNone <|
    .write {h with extra := h.extra.put x .undef} (.done ())

def declareOne : Command → Code Unit
  | .declare x _ | .create (some x) _ | .enumerate x .. => reserve x
  | _ => .done ()

theorem declared (c h) :
    effect (declareOne c) h = (declare h c).map receipt := by
  cases c with
  | declare x | enumerate x =>
    rw [declareOne,reserve,effect,declare]
    cases (h.extra.lookup x).isNone <;> rfl
  | create dest =>
    cases dest with
    | none => rfl
    | some x =>
      rw [declareOne,reserve,effect,declare]
      cases (h.extra.lookup x).isNone <;> rfl
  | _ => rfl

def command : Command → Code Unit
  | .declare x e => (expression e).bind (update x)
  | .create dest spec => successful dest spec
  | .throws expected dest spec => failure expected dest spec
  | .define b k desc => define b k desc
  | .assign b k expr => set b k expr
  | .remove b k => remove b k
  | .enumerate x b k dest => enumerate x b k dest
  | .assert expr =>
    (expression expr).bind fun v => insist (decide (v = flag true)) (note (.seen v))
  | .same x y =>
    (expression x).bind fun a =>
    (expression y).bind fun b =>
    insist (Test262.Properties.same a b) (note (.same a b))

theorem command_effect (c h) :
    effect (command c) h = (phase h c).map receipt := by
  cases c with
  | declare x expr =>
    rw [command,sequence,expression_effect,phase]
    cases evaluate h expr with
    | none => rfl
    | some pair => exact updated x pair.1 pair.2
  | create => exact successful_effect ..
  | «throws» => exact failure_effect ..
  | define => exact defined ..
  | assign => exact set_effect ..
  | remove => exact removed ..
  | enumerate => exact enumerate_effect ..
  | assert expr =>
    rw [command,sequence,expression_effect,phase]
    cases evaluate h expr with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = flag true) <;> rfl
  | same x y =>
    rw [command,sequence,expression_effect,phase]
    cases evaluate h x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,expression_effect]
      cases evaluate t y with
      | none => rfl
      | some pair =>
        rcases pair with ⟨b,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases Test262.Properties.same a b <;> rfl

def instruction (c : Command) : Code Unit :=
  (command c).bind fun _ => .read fun h => insist (!h.extra.invalid) (.done ())

theorem instruction_effect (c h) :
    effect (instruction c) h = (step h c).map receipt := by
  rw [instruction,sequence,command_effect,step]
  cases phase h c with
  | none => rfl
  | some t =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,receipt]
    rw [effect]
    cases t.extra.invalid <;> rfl

theorem stepped {h c t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) h)
      (Flow.VM.start (.done ()) t) ↔ Phase h c t ∧ t.extra.invalid = false :=
  (Flow.Linear.Commands.trace (instruction_effect c h)).trans step_iff

end JsProof.Test262.ObjectCreate.CreateFlow
