import Test262YieldRelationOuter

/-!
Every client reads done, value and the assignment target before
the next request. Observe the assignment in the actual client state
rather than reconstructing it from the argument list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

structure Observation where
  done : V
  value : V
  assigned : V
  deriving Repr, DecidableEq, Lean.ToExpr

structure Step where
  sent : Datum
  expected : Observation
  deriving Repr, Lean.ToExpr

structure Program where
  inherited : Bool
  code : List Operand
  commands : List Step
  deriving Repr, Lean.ToExpr

def observe (s : State) (id : Nat) : Option Observation := do
  let done ← get s.store.heap id (key "done")
  let value ← get s.store.heap id (key "value")
  return ⟨done,value,s.store.value⟩

def inspect (s : State) (arg : V) : Option (Observation × State) := do
  let (i,t) ← next s arg
  return (← observe t i,t)

def run (s : State) : List Step → Option State
  | [] => match s.phase with
    | .closed => some s
    | _ => none
  | step::rest => do
    let (obs,t) ← inspect s (.primitive step.sent)
    guard (decide (obs = step.expected))
    run t rest

inductive Ran : State → List Step → State → Prop where
  | done : s.phase = .closed → Ran s [] s
  | more : Next s (.primitive step.sent) i t → observe t i = some step.expected →
      Ran t rest u → Ran s (step::rest) u

theorem ran {s xs u} (ok : run s xs = some u) : Ran s xs u := by
  induction xs generalizing s with
  | nil =>
    rw [run] at ok
    cases phase : s.phase <;> rw [phase] at ok <;> cases ok
    exact .done phase
  | cons x rest ih =>
    rw [run] at ok
    obtain ⟨⟨obs,t⟩,call,rest⟩ := unpack ok
    obtain ⟨_,equal,later⟩ := unpack rest
    obtain ⟨⟨i,z⟩,step,rest⟩ := unpack call
    obtain ⟨seen,hit,eq⟩ := unpack rest
    cases eq
    have same : obs = x.expected := of_decide_eq_true (guarded equal)
    exact .more (sent step) (same ▸ hit) (ih later)

def observed (strict : Bool) (p : Program) := do
  let s ← initial strict p.inherited p.code
  run s p.commands

def Passed (strict : Bool) (p : Program) :=
  ∃ s t, initial strict p.inherited p.code = some s ∧ Ran s p.commands t

theorem passed {strict p} (yes : (observed strict p).isSome = true) : Passed strict p := by
  cases eq : observed strict p with
  | none => rw [eq] at yes;cases yes
  | some t =>
    obtain ⟨_,init,rest⟩ := unpack eq
    exact ⟨_,_,init,ran rest⟩

end JsProof.Test262.YieldRelation
