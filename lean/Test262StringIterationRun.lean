import Test262StringIterationStep

/-! A straight-line sequence of observations. Every expected reference
must denote an earlier evaluated String declaration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringIteration
open Objects
open Strings.Composition (Term Env Evaluates)

structure Program where
  declarations : StringExpression.Program
  subject : Term
  observations : List Observation
  deriving Lean.ToExpr

def run (env : Env) (f : Frame) : List Observation → Option Frame
  | [] => some f
  | x :: xs => do run env (← step env f x) xs

inductive Runs (env : Env) : Frame → List Observation → Frame → Prop where
  | stop : Runs env f [] f
  | cons : Step env f x t → Runs env t xs u → Runs env f (x :: xs) u

theorem executed (ok : run env f xs = some u) : Runs env f xs u := by
  induction xs generalizing f with
  | nil => cases ok;exact .stop
  | cons x xs ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def execute (p : Program) := do
  let env ← StringExpression.run [] p.declarations
  let s ← p.subject.eval env
  run env (start s) p.observations

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ env s f, StringExpression.Runs [] p.declarations env ∧
    Evaluates env p.subject s ∧ Started s (start s) ∧ Runs env (start s) p.observations f

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p with
  | none => rw [hit] at ok;cases ok
  | some f =>
    obtain ⟨env,bindings,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨s,eval,done⟩ := Assign.bind_some_iff.mp rest
    have known := Strings.Composition.evaluates_iff.mp eval
    exact ⟨env,s,f,StringExpression.executed bindings,known,
      started known.representable,executed done⟩

end JsProof.Test262.StringIteration
