import FlowClassBoxExpression

/-! Hoisted function bindings allocate during instantiation. Variable
    initializers run only during execution. Keep every conversion, caught
    TypeError and successful assertion in the interpreter's event log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

def setLocal (x : String) (v : V) : Code Unit :=
  .read fun h => .write (put h x v) (.done ())

def declareOne : Command → Code Unit
  | .function x v => .read fun h =>
    insist (lookup h x).isNone ((function v).bind (setLocal x))
  | .declaration x _ => .read fun h =>
    insist (lookup h x).isNone (setLocal x .undef)
  | _ => .done ()

theorem declared (c h) :
    effect (declareOne c) h = (declare h c).map receipt := by
  cases c with
  | function x v | declaration x _ =>
    rw [declareOne,effect,declare]
    cases (lookup h x).isNone <;> rfl
  | _ => rfl

def instruction : Command → Code Unit
  | .function .. | .declaration _ none => .done ()
  | .declaration x (some e) => (expression e).bind (setLocal x)
  | .push x v => push x v
  | .same positive lhs rhs =>
    (expression lhs).bind fun a =>
    (expression rhs).bind fun b =>
    insist (decide (decide (a = b) = positive)) (note (.same positive a b))
  | .assert e =>
    (expression e).bind fun v =>
    insist (decide (v = flag true)) (note (.assertion v))
  | .throws e =>
    (expression e).bind fun v =>
    (conversion .valueOf v).bind fun
      | .typeError => note .caught
      | _ => .blocked "expected TypeError from Object.prototype.valueOf"

theorem instruction_effect (c h) :
    effect (instruction c) h = (step h c).map receipt := by
  cases c with
  | function => rfl
  | declaration x o =>
    cases o with
    | none => rfl
    | some e =>
      rw [instruction,sequence,expression_effect,step]
      cases evaluate h e <;> rfl
  | push => exact push_effect ..
  | assert e =>
    rw [instruction,sequence,expression_effect,step]
    cases evaluate h e with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = flag true) <;> rfl
  | same positive lhs rhs =>
    rw [instruction,sequence,expression_effect,step]
    cases evaluate h lhs with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,expression_effect]
      cases evaluate t rhs with
      | none => rfl
      | some pair =>
        rcases pair with ⟨b,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (decide (a = b) = positive) <;> rfl
  | throws e =>
    rw [instruction,sequence,expression_effect,step]
    cases evaluate h e with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,converted]
      cases convert t .valueOf v with
      | none => rfl
      | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem stepped {c h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) h)
      (Flow.VM.start (.done ()) t) ↔ Step h c t :=
  (Flow.Linear.Commands.trace (instruction_effect c h)).trans step_iff

end JsProof.Test262.ObjectBox.BoxFlow
