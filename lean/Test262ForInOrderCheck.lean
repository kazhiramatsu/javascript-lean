import Test262ForInOrderUpdate

/-!
A dense list projects the local array mutated only by push.
The observer checks length and SameValue on every element. A nonempty
list of trials keeps the data and getter redefinitions separate and
accepts the Script only when both succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open GeneratorMeta (ascii key num flag str Store)
open JsProof.Values (Text)
open JsProof.Objects.Properties (Fields Applied)
open JsProof.Objects.ForIn (still run Walk budget)

def push : List Text → List Text → List Text
  | out,[] => out
  | out,k::rest => push (out ++ [k]) rest

theorem append_trace (out names : List Text) : push out names = out ++ names := by
  induction names generalizing out with
  | nil => exact (List.append_nil out).symm
  | cons head tail ih =>
    rw [push,ih,List.append_assoc]
    rfl

def compare : List Text → List Text → Bool
  | [],[] => true
  | x::xs,y::ys => Harness.same (.text y) (.text x) && compare xs ys
  | _,_ => false

theorem compare_iff {actual expected : List Text} : compare actual expected = true ↔
    actual = expected := by
  induction actual generalizing expected with
  | nil =>
    cases expected with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => constructor <;> intro eq <;> cases eq
  | cons x xs ih =>
    cases expected with
    | nil => constructor <;> intro eq <;> cases eq
    | cons y ys =>
      rw [compare,Bool.and_eq_true,Harness.same_iff,Values.Datum.text.injEq,ih]
      constructor
      · rintro ⟨rfl,rfl⟩; rfl
      · intro eq; cases eq; exact ⟨rfl,rfl⟩

def compareArray (keys expected : List Text) :=
  let actual := push [] keys
  decide (expected.length = actual.length) && compare actual expected

theorem compared {keys expected : List Text} : compareArray keys expected = true ↔
    keys = expected := by
  unfold compareArray
  rw [append_trace,List.nil_append,Bool.and_eq_true,compare_iff]
  exact ⟨And.right,fun eq => ⟨decide_eq_true (congrArg List.length eq.symm),eq⟩⟩

structure Trial where
  plan : Plan
  expected : List Text
  deriving DecidableEq, Lean.ToExpr

def Trial.check (q : Trial) :=
  (evaluate q.plan).any (fun pair => compareArray pair.1 q.expected)

def Trial.Executed (q : Trial) :=
  ∃ h t, Prepared (initial q.plan) q.plan.changes h ∧
    run (act q.plan) (budget h) h (Objects.ForIn.start 0) = some (q.expected,t)

theorem Trial.check_iff (q : Trial) : q.check = true ↔ q.Executed := by
  constructor
  · intro ok
    cases result : evaluate q.plan with
    | none => rw [Trial.check,result] at ok; cases ok
    | some pair =>
      obtain ⟨keys,t⟩ := pair
      rw [Trial.check,result,Option.any_some] at ok
      have matchKeys : keys = q.expected := compared.mp ok
      unfold evaluate at result
      obtain ⟨h,setup,walk⟩ := Objects.ForIn.unpack result
      subst keys
      exact ⟨h,t,prepared_iff.mp setup,walk⟩
  · rintro ⟨h,t,setup,walk⟩
    have computed : evaluate q.plan = some (q.expected,t) := by
      rw [evaluate,ForInOrder.setup,setup.computes]
      exact walk
    rw [Trial.check,computed,Option.any_some]
    exact compared.mpr rfl

theorem Trial.Executed.history {q : Trial} (ok : q.Executed) :
    q.expected.Nodup ∧ ∃ h t, Prepared (initial q.plan) q.plan.changes h ∧
      Walk (act q.plan) h (Objects.ForIn.start 0) q.expected t ∧
      (q.plan.late = none → t = h ∧ ∀ k, Properties.Enumerates h 0 k ↔
        ∃ name ∈ q.expected, k = .string name) := by
  obtain ⟨h,t,before,evaluation⟩ := ok
  have walk := Objects.ForIn.sound evaluation
  refine ⟨walk.once,h,t,before,walk,fun static => ?_⟩
  rw [act,static] at walk
  exact ⟨walk.unchanged,property_iff walk⟩

structure Program where
  first : Trial
  rest : List Trial := []
  deriving DecidableEq, Lean.ToExpr

def Program.all (p : Program) := p.first :: p.rest

def check (p : Program) := p.all.all Trial.check

theorem check_iff {p : Program} : check p = true ↔ ∀ q ∈ p.all, q.Executed := by
  rw [check,Values.checked_all]
  exact ⟨fun yes q mem => q.check_iff.mp (yes q mem),fun yes q mem => q.check_iff.mpr (yes q mem)⟩

end JsProof.Test262.ForInOrder
