import ObjectDefineOwn
import Test262TypedArrayIndexPlan

/-! Project the canonical numeric keys of %TypedArray%.prototype onto
a fresh extensible ordinary object. No such keys are present initially.
A direct assignment creates a fresh writable data property. A getter
installed by defineProperty has both flags false. The actual getter
bodies cannot be reached by any verified indexed query. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Datum Number)

inductive Binding where
  | data (value : Datum)
  | throwing (id : ObjectId)
  deriving Repr, Lean.ToExpr

def Binding.fields : Binding → Objects.Properties.Fields
  | .data value => .full (.fresh (.primitive value))
  | .throwing id => {getter := some (some id)}

structure Override where
  key : Key
  binding : Binding
  deriving Repr, Lean.ToExpr

def startup : List Override → Object → Option Object
  | [],o => some o
  | op :: rest,o => do
    let some (.numeric _) := route op.key | none
    guard ((o.own op.key).isNone)
    let updated ← Objects.Properties.define o op.key op.binding.fields
    startup rest updated

inductive Installed : List Override → Object → Object → Prop where
  | nil : Installed [] o o
  | cons {op : Override} {o : Object} :
      Classified op.key (.numeric n) → o.own op.key = none →
      Objects.Properties.Applied o op.key op.binding.fields next →
      Installed rest next after → Installed (op :: rest) o after

theorem startup_iff {ops : List Override} {o after : Object} :
    startup ops o = some after ↔ Installed ops o after := by
  constructor
  · intro yes
    induction ops generalizing o with
    | nil => cases yes;exact .nil
    | cons op rest ih =>
      rw [startup] at yes
      cases found : route op.key with
      | none => rw [found] at yes;cases yes
      | some kind =>
        rw [found] at yes
        cases kind with
        | ordinary => cases yes
        | numeric n =>
          obtain ⟨_,clear,more⟩ := Assign.bind_some_iff.mp yes
          obtain ⟨next,done,tail⟩ := Assign.bind_some_iff.mp more
          have missing : o.own op.key = none := by
            cases old : o.own op.key with
            | none => rfl
            | some d => rw [old] at clear;cases clear
          exact .cons (classified_iff.mp found) missing
            (Objects.Properties.define_iff.mp done) (ih tail)
  · intro installed
    induction installed with
    | nil => rfl
    | cons key clear update _ ih =>
      rw [startup,key.run]
      dsimp only
      rw [clear]
      change (Objects.Properties.define _ _ _).bind _ = _
      rw [Objects.Properties.define_iff.mpr update];exact ih

structure Program where
  prototype : List Override
  sample : Sample
  queries : List Query
  deriving Repr, Lean.ToExpr

def Program.detach (p : Program) := p.sample.detached

def check (p : Program) :=
  (startup p.prototype {}).isSome && p.sample.check &&
    p.queries.all (Query.check p.sample)

end JsProof.Test262.TypedArrayIndex
