import FlowClassLineageInvoke

/-! Connect each expression and its completion to the same
    heap. A caught TypeError does not roll back evaluation effects. -/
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

def expression : Term → Code Answer
  | .read v => (input v).bind fun x => .done (.normal x)
  | .inspect q v =>
    (input v).bind fun x => (view q x).bind fun a => .done (.normal a)
  | .get reflect v => (input v).bind fun x => get reflect x
  | .contains call v a => (input v).bind fun x => contains call x a
  | .test v f => (input v).bind fun x => (input f).bind fun b => test x b
  | .create v props =>
    (input v).bind fun x => (properties props).bind fun arg => created x arg
  | .invoke kind f vs =>
    (input f).bind fun fn => (args vs).bind fun xs => enter kind fn xs

theorem expression_effect (e h) : effect (expression e) h = evaluate h e := by
  cases e <;> rw [expression,sequence,input_effect,evaluate]
  all_goals
    generalize operand h _ = item
    rcases item with _ | ⟨x,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
  · rfl
  · rename_i q _
    have seen := view_effect q x t
    unfold Reads at seen
    rw [sequence,seen]
    cases inspect t q x <;> rfl
  · exact get_effect _ _ _
  · exact contains_effect _ _ _ _
  · rename_i _ f
    rw [sequence,input_effect]
    cases operand t f with
    | none => rfl
    | some p => cases p; exact test_effect _ _ _
  · rename_i _ props
    rw [sequence,properties_effect]
    cases propertiesArg t props with
    | none => rfl
    | some p => cases p; exact created_effect _ _ _
  · rename_i kind _ vs
    rw [sequence,args_effect]
    cases arguments t vs with
    | none => rfl
    | some p => cases p; exact enter_effect _ _ _ _

theorem evaluated {e h r t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expression e) h)
      (Flow.VM.start (.done r) t) ↔ Evaluates h e r t := by
  rw [Flow.Linear.trace_iff,expression_effect,evaluate_iff]

def value (e : Term) : Code V :=
  (expression e).bind fun
    | .normal v => .done v
    | _ => .blocked "expression did not complete normally"

theorem value_effect (e h) : effect (value e) h = normal h e := by
  rw [value,sequence,expression_effect,normal]
  cases evaluate h e with
  | none => rfl
  | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl

end JsProof.Test262.ObjectLineage.LineageFlow
