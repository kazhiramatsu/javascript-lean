import FlowClassLineageBinding

/-! A pair of observations is evaluated in sequence. Caught
    errors are recorded on the throw heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def note (event : Event) : Code Unit :=
  .read fun h => .write (record h event) (.done ())

def instruction : Command → Code Unit
  | .function .. | .declare _ none => .done ()
  | .subclass x =>
    .read fun h =>
    insist (h.extra.classes.contains x && (lookup h x).isNone)
      ((generate .subclass).bind (bindLocal x))
  | .declare x (some e) | .assign x e => rebind x e
  | .prototype x e => replace x e
  | .same positive lhs rhs =>
    (value lhs).bind fun a =>
    (value rhs).bind fun b =>
    insist (decide (decide (a = b) = positive)) (note (.same positive a b))
  | .assert e => (value e).bind fun v =>
    insist (decide (v = flag true)) (note (.assertion v))
  | .throws e =>
    insist e.catchable <|
    (expression e).bind fun
      | .typeError => note .caught
      | _ => .blocked "expected TypeError"

theorem instruction_effect (cmd h) :
    effect (instruction cmd) h = (step h cmd).map receipt := by
  cases cmd with
  | function => rfl
  | declare x init =>
    cases init with
    | none => rfl
    | some e => exact rebind_effect x e h
  | assign x e => exact rebind_effect x e h
  | prototype x e => exact replace_effect x e h
  | subclass x =>
    rw [instruction,effect,step]
    cases h.extra.classes.contains x && (lookup h x).isNone <;> rfl
  | same pos lhs rhs =>
    rw [instruction,sequence,value_effect,step]
    cases normal h lhs with
    | none => rfl
    | some p =>
      rcases p with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,value_effect]
      cases normal t rhs with
      | none => rfl
      | some p =>
        rcases p with ⟨b,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (decide (a = b) = pos) <;> rfl
  | assert e =>
    rw [instruction,sequence,value_effect,step]
    cases normal h e with
    | none => rfl
    | some p =>
      rcases p with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = flag true) <;> rfl
  | throws e =>
    rw [instruction,step]
    cases e.catchable with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,sequence,expression_effect]
      cases evaluate h e with
      | none => rfl
      | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl

theorem stepped {c h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) h)
      (Flow.VM.start (.done ()) t) ↔ Step h c t :=
  (Flow.Linear.Commands.trace (instruction_effect c h)).trans step_iff

theorem caught {e : Term} {h t} (ok : e.catchable = true) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction (.throws e)) h)
      (Flow.VM.start (.done ()) t) ↔
        ∃ u, Evaluates h e .typeError u ∧ t = record u .caught :=
  stepped.trans ⟨And.right, fun x => ⟨ok,x⟩⟩

end JsProof.Test262.ObjectLineage.LineageFlow
