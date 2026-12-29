import ObjectReflectPrevent

/-! ECMA-262 2025 §§7.3.15, 20.1.2 and 28.1.11.
Three Object mutations share the [[PreventExtensions]] prefix. A
refusal becomes TypeError in all three cases. Reflect returns false.
An abrupt completion propagates with its post-trap heap unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Integrity

inductive Mutation where
  | prevent
  | set (level : Level)
  deriving Repr, Lean.ToExpr

variable {S : Type}

def Mutation.run (ops : Ops S) (h : Heap S) (i : ObjectId) :
    Mutation → Option (Outcome S Value)
  | .set level => Integrity.apply ops h (.object i) (.set level)
  | .prevent => after (ops.prevent h i) fun ok t =>
    if ok then some (.normal (.object i),t) else some (.typeError,t)

variable {ops : Ops S} {h t : Heap S} {i : ObjectId} {v : Value}

theorem Mutation.refused (no : ops.prevent h i = some (.normal false,t)) (action : Mutation) :
    Mutation.run ops h i action = some (.typeError,t) := by
  cases action with
  | prevent => rw [Mutation.run,no];rfl
  | set level => exact (prevention_failed no level).2

theorem Mutation.thrown (throwing : ops.prevent h i = some (.throwValue v,t)) (action : Mutation) :
    Mutation.run ops h i action = some (.throwValue v,t) := by
  cases action with
  | prevent => rw [Mutation.run,throwing];rfl
  | set level => rw [Mutation.run,Integrity.apply,Integrity.run,beginTask,throwing];rfl

theorem Mutation.failed (failure : ops.prevent h i = some (.typeError,t)) (action : Mutation) :
    Mutation.run ops h i action = some (.typeError,t) := by
  cases action with
  | prevent => rw [Mutation.run,failure];rfl
  | set level => rw [Mutation.run,Integrity.apply,Integrity.run,beginTask,failure];rfl

theorem Mutation.forwarded_false {hooks : Proxy.Hooks S} {target handler f : ObjectId}
    {u : Heap S} (live : hooks.base.link h i = .live target handler)
    (plain : hooks.base.link h target = .ordinary)
    (lookup : hooks.base.lookup h handler .preventExtensions = (.normal (some f),t))
    (reply : hooks.prevent t f handler target = (.normal false,u))
    (base : Reflection.Ops S) (action : Mutation) :
    Reflection.Executes (Reflection.Prevent.ops base hooks) h .prevent (.object i) []
      (.normal (Reflection.Trap.flag false),u) ∧
    Mutation.run (Proxy.ops hooks) h i action = some (.typeError,u) := by
  refine ⟨Reflection.Prevent.refused live plain lookup reply,Mutation.refused ?_ action⟩
  change Proxy.prevent hooks h i = _
  rw [Proxy.prevent,Proxies.trapped_after_lookup live plain lookup,reply]
  rfl

end JsProof.Objects.Integrity
