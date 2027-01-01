import FlowClassBoxView

/-! Compile recursive expressions. The right operand sees all writes
    of the left. A short-circuit does not evaluate it, even if it would
    allocate, throw or block. Operands of a comma sequence are literals
    in this grammar. The binary operation is the existing pure primitive
    operation, including ObjectBox's exact dyadic rounding rules. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

def comma (v : V) : List V → Code V
  | [] => .done v
  | x::xs => (.done v : Code V).bind fun _ => comma x xs

theorem comma_effect (v xs h) :
    effect (comma v xs) h = some (last v xs,h) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih x

def combine (op : Binary) (a : V) (right : Code V) : Code V :=
  if bypass op a then .done a
  else right.bind fun b => .read fun t => fetch (binary t op a b) .done

theorem skipped {op a} (short : bypass op a = true) (h right) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (combine op a right) h)
      (Flow.VM.start (.done a) h) := by
  rw [Flow.Linear.trace_iff,combine,short]
  rfl

def expression : Term → Code V
  | .literal v => .done v
  | .binding x => .read fun h => fetch (lookup h x) .done
  | .global b => .done (.object b.ctor)
  | .unboundType x => .read fun h => .done (typeof h ((lookup h x).getD .undef))
  | .symbol => emit freshSymbol
  | .lambda _ v => function v
  | .object fields => record fields
  | .array elements => array elements
  | .sequence x xs => comma x xs
  | .construct mode arg _ => (expression arg).bind (applyBox mode)
  | .inspect op arg => (expression arg).bind fun v => query v op
  | .combine op lhs rhs => (expression lhs).bind fun a => combine op a (expression rhs)

theorem expression_effect (e h) :
    effect (expression e) h = evaluate h e := by
  induction e generalizing h with
  | literal | global | unboundType | symbol => rfl
  | lambda => exact function_effect ..
  | object => exact record_effect ..
  | array => exact array_effect ..
  | sequence => exact comma_effect ..
  | binding x =>
    rw [expression,effect,evaluate]
    cases lookup h x <;> rfl
  | construct mode arg _ ih =>
    rw [expression,sequence,ih,evaluate]
    cases evaluate h arg with
    | none => rfl
    | some p => exact apply_effect mode p.1 p.2
  | inspect op arg ih =>
    rw [expression,sequence,ih,evaluate]
    cases evaluate h arg with
    | none => rfl
    | some p => exact query_effect p.1 op p.2
  | combine op lhs rhs l r =>
    rw [expression,sequence,l,evaluate]
    cases evaluate h lhs with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [combine]
      cases bypass op a with
      | true => rfl
      | false =>
        rw [ite_eq_right (by decide),ite_eq_right (by decide),sequence,r]
        cases evaluate t rhs with
        | none => rfl
        | some pair =>
          rcases pair with ⟨b,u⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [effect]
          cases binary u op a b <;> rfl

theorem evaluated {e h v t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expression e) h)
      (Flow.VM.start (.done v) t) ↔ Evaluates h e v t := by
  rw [Flow.Linear.trace_iff,expression_effect,evaluate_iff]

end JsProof.Test262.ObjectBox.BoxFlow
