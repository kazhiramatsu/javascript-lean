import Test262UsingOfAssignment
import Test262AsyncEdgeQueue

/-!
Execution effects are projected separately for each grammar branch.
The var bindings in the computed assignment are represented by the
matrix, target and resulting array projection. No closure from a
dormant declaration has been invoked. The null declarations and both
breaks restore their outer scopes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UsingOf
open GeneratorMeta (unpack num)
open Completions (State Scalar)

inductive Program where
  | dormant (body : Body)
  | nulls (two : Bool)
  | immediateBreak
  | assign (q : Source)
  deriving DecidableEq, Lean.ToExpr

structure Outcome where
  value : Completions.Completion
  state : State
  code : Option Body := none
  assigned : Option Trace := none
  comparisons : List (Objects.Value × Objects.Value) := []

def action (strict : Bool) : Program → Option Outcome
  | .dormant b => do
    let (c,s) ← declare strict {}
    pure {value := c,state := s,code := some b}
  | .nulls two => do
    let (c,s) ← inBlock (block strict two).eval {}
    pure {value := c,state := s}
  | .immediateBreak => do
    let (c,s) ← both {}
    pure {value := c,state := s}
  | .assign q => do
    guard (q.last < 3)
    let t ← assignment q
    guard (num t.size = num q.size)
    guard (t.observed = num q.expected)
    pure { value := Completions.undefined, state := {}, assigned := some t,
           comparisons := [(num t.size,num q.size),(t.observed,num q.expected)]}

def Run (strict : Bool) (p : Program) (out : Outcome) :=
  action strict p = some out ∧ out.value.kind = .normal

def check (strict : Bool) (p : Program) :=
  (action strict p).any fun out => decide (out.value.kind = .normal)

theorem check_iff {strict p} : check strict p = true ↔ ∃ out, Run strict p out := by
  unfold check Run
  cases action strict p with
  | none => constructor
            · intro eq; cases eq
            · rintro ⟨_,eq,_⟩; cases eq
  | some r =>
    constructor
    · exact fun h => ⟨r,rfl,of_decide_eq_true h⟩
    · rintro ⟨_,eq,normal⟩; cases eq; exact decide_eq_true normal

theorem untouched (strict : Bool) (b : Body) :
    ∃ out, Run strict (.dormant b) out ∧ out.code = some b ∧
      out.value.asValue = (prior strict).getD .undef ∧
      out.state = ({} : State).declare "f" .asyncFunction ∧
      Completions.lookup "f" out.state.env = some (.closure .asyncFunction 0) ∧
      out.comparisons = [] := by
  obtain ⟨defined,lookup⟩ := declaration {} strict
  refine ⟨⟨⟨.normal,prior strict⟩,({} : State).declare "f" .asyncFunction,some b,none,[]⟩,⟨?_,rfl⟩,rfl,rfl,rfl,lookup,rfl⟩
  rw [action,defined]
  rfl

theorem null_completion {strict two out} (run : Run strict (.nulls two) out) :
    out.state.env = [] ∧ out.value = ⟨.normal,prior strict⟩ ∧ out.comparisons = [] := by
  have ok := run.1
  rw [action] at ok
  obtain ⟨⟨_,_⟩,body,ok⟩ := unpack ok
  cases ok
  obtain ⟨env,completion,_⟩ := block_clean body
  exact ⟨env,completion,rfl⟩

theorem break_completion {strict out} (run : Run strict .immediateBreak out) :
    out.state.env = [] ∧ out.value = Completions.undefined ∧ out.comparisons = [] := by
  have ok := run.1
  obtain ⟨t,done,restored,_⟩ := both_clean {}
  rw [action,done] at ok
  cases ok
  exact ⟨restored,rfl,rfl⟩

theorem result {strict q out} (run : Run strict (.assign q) out) :
    ∃ t, out.assigned = some t ∧ out.comparisons =
      [(num 1,num 1),(t.observed,t.observed)] ∧
      num q.size = num 1 ∧ t.target = num q.expected ∧
      ((q.last = 0 ∧ t.observed = num q.a) ∨ (q.last = 1 ∧ t.observed = num q.b) ∨
        (q.last = 2 ∧ t.observed = num q.c)) := by
  have ok := run.1
  rw [action] at ok
  obtain ⟨_,small,ok⟩ := unpack ok
  obtain ⟨t,done,ok⟩ := unpack ok
  obtain ⟨_,size,ok⟩ := unpack ok
  obtain ⟨_,first,ok⟩ := unpack ok
  cases ok
  obtain ⟨len,final,valid⟩ := projected (AsyncEdge.guard_true small) done
  have sizeEq := AsyncEdge.guard_true size
  have elemEq := AsyncEdge.guard_true first
  refine ⟨t,rfl,?_,sizeEq.symm.trans (congrArg num len),final.trans elemEq,valid⟩
  dsimp only
  rw [← sizeEq,← elemEq,len]

end JsProof.Test262.UsingOf
