import FlowClassCreateConstructor

/-! Object literal fields take effect in source order after evaluating
    their RHS. Type tests, equality and conjunction retain the last
    operand's world. A skipped RHS contributes no events. -/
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

def expression : Expr → Code V
  | .literal v => .done v
  | .ref b => .read fun h => fetch (resolve h.extra b) .done
  | .blank => object ordinary
  | .put left k right =>
    (expression left).bind fun
      | .object id =>
        (expression right).bind fun v =>
        .read fun h =>
        fetch (h.node id) fun o =>
        .write (h.setNode id (o.put k (.fresh v))) (.done (.object id))
      | _ => .blocked "missing object literal"
  | .function fx => .read fun h => function h.extra fx
  | .array => fetch (Arrays.literal (some Brand.array.prototype) []) object
  | .arguments => argumentsValue
  | .construct ctor args => construct ctor args
  | .own b k => own b k
  | .lookup b k => access b k
  | .snapshot b k => snapshot b k
  | .typeOf x => (expression x).bind fun v => .read fun h => .done (typeof h v)
  | .strict x y =>
    (expression x).bind fun a =>
    (expression y).bind fun b => .done (flag (ObjectBox.strict a b))
  | .both x y =>
    (expression x).bind fun a =>
    if ObjectBox.truth a then expression y else .done a

theorem expression_effect (e h) :
    effect (expression e) h = evaluate h e := by
  induction e generalizing h with
  | literal | blank | function | arguments => rfl
  | array =>
    rw [expression,evaluate]
    cases Arrays.literal (some Brand.array.prototype) [] <;> rfl
  | construct => exact construct_effect ..
  | own => exact own_effect ..
  | lookup => exact access_effect ..
  | snapshot => exact snapshot_effect ..
  | ref b =>
    rw [expression,effect,evaluate]
    cases resolve h.extra b <;> rfl
  | typeOf x ih =>
    rw [expression,sequence,ih,evaluate]
    cases evaluate h x <;> rfl
  | put x k y lhs rhs =>
    rw [expression,sequence,lhs,evaluate]
    cases evaluate h x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      cases a with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,rhs]
        cases evaluate t y with
        | none => rfl
        | some pair =>
          rcases pair with ⟨b,u⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [effect]
          cases u.node i <;> rfl
      | _ => rfl
  | strict x y lhs rhs =>
    rw [expression,sequence,lhs,evaluate]
    cases evaluate h x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,rhs]
      cases evaluate t y <;> rfl
  | both x y lhs rhs =>
    rw [expression,sequence,lhs,evaluate]
    cases evaluate h x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases ObjectBox.truth a with
      | false => rfl
      | true => exact rhs t

theorem evaluated {e h v t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expression e) h)
      (Flow.VM.start (.done v) t) ↔ Evaluates h e v t := by
  rw [Flow.Linear.trace_iff,expression_effect,evaluate_iff]

end JsProof.Test262.ObjectCreate.CreateFlow
