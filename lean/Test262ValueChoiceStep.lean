import Test262ObjectValues
import ObjectCompound
import ValueLogic

/-!
Logical expressions over the existing M2 tree, generalized to arbitrary stateful GetValue leaves. The relational rules distinguish returning a chosen operand from converting it to Boolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)

/-- A leaf supplies the complete GetValue operation and all its effects.
A missing result denotes an unsupported primitive, never a JS exception. -/
abbrev Action (S A : Type) := A → Heap S → Option (Outcome S V)
abbrev ResultOf (S : Type) := Outcome S V → Prop

variable {A S : Type}

def nullish : V → Bool
  | .primitive .null | .primitive .undef => true
  | _ => false

def view (v : V) : Output V := .ret v (truthy v) (nullish v)

def right (op : Logical) (v : V) := op.takesRight (view v)

def invert (v : V) := flag (!truthy v)

def eval (read : Action S A) : Tree A → Heap S → Option (Outcome S V)
  | .leaf a,h => read a h
  | .neg e,h => chain (eval read e h) fun v t => some (.normal (invert v),t)
  | .bin op l r,h => chain (eval read l h) fun v t =>
    if right op v then eval read r t else some (.normal v,t)
  | .cond c y n,h => chain (eval read c h) fun v t =>
    if truthy v then eval read y t else eval read n t

/-- A non-normal first computation has no premise about any later read.
A successful one passes the updated heap to the chosen branch. -/
inductive After (first : ResultOf S) (k : V → Heap S → ResultOf S) : ResultOf S where
  | typeError (head : first (.typeError,h)) : After first k (.typeError,h)
  | throwValue (head : first (.throwValue v,h)) : After first k (.throwValue v,h)
  | normal (head : first (.normal v,h)) (next : k v h out) : After first k out

theorem chain_after {a : Option (Outcome S V)}
    {f : V → Heap S → Option (Outcome S V)} {p : ResultOf S}
    {q : V → Heap S → ResultOf S} (out : Outcome S V)
    (one : ∀ o, a = some o ↔ p o) (two : ∀ v t o, f v t = some o ↔ q v t o) :
    chain a f = some out ↔ After p q out := by
  rw [Objects.Compound.chain_iff two]
  constructor
  · intro ok
    cases ok with
    | failed h => exact .typeError ((one _).mp h)
    | thrown h => exact .throwValue ((one _).mp h)
    | normal h t => exact .normal ((one _).mp h) t
  · intro ok
    cases ok with
    | typeError h => exact .failed ((one _).mpr h)
    | throwValue h => exact .thrown ((one _).mpr h)
    | normal h t => exact .normal ((one _).mpr h) t

def Runs (read : Action S A) : Tree A → Heap S → ResultOf S
  | .leaf a,h => fun out => read a h = some out
  | .neg e,h => After (Runs read e h) fun v t out => out = (.normal (invert v),t)
  | .bin op l r,h => After (Runs read l h) fun v t out =>
    if right op v then Runs read r t out else out = (.normal v,t)
  | .cond c y n,h => After (Runs read c h) fun v t out =>
    if truthy v then Runs read y t out else Runs read n t out

theorem eval_iff (read : Action S A) (e : Tree A) (h : Heap S) (out : Outcome S V) :
    eval read e h = some out ↔ Runs read e h out := by
  induction e generalizing h out with
  | leaf a => exact Iff.rfl
  | neg e ih =>
    rw [eval,Runs]
    apply chain_after out (ih h)
    intro v t o
    exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some ok.symm⟩
  | bin op l r lhs rhs =>
    rw [eval,Runs]
    apply chain_after out (lhs h)
    intro v t o
    cases right op v with
    | true => exact rhs t o
    | false => exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some ok.symm⟩
  | cond c y n test yes no =>
    rw [eval,Runs]
    apply chain_after out (test h)
    intro v t o
    cases truthy v with
    | true => exact yes t o
    | false => exact no t o

theorem deterministic {read : Action S A} {e h a b}
    (x : Runs read e h a) (y : Runs read e h b) : a = b :=
  Option.some.inj (((eval_iff read e h a).mpr x).symm.trans ((eval_iff read e h b).mpr y))

end JsProof.Test262.ValueChoice
