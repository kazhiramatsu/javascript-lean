import Test262WhileGuardEffects
import Test262GeneratorMetaSyntax

/-!
The parser admits a sequence of trials over one global variable. Each guard comparing with !== succeeds only when the strict comparison is true and execution ended normally in the admitted one-test budget. Exhaustion cannot satisfy the comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileGuard
open WhileLoop (Code Order Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open GeneratorMeta (unpack)

structure Trial where
  order : Order
  guardExpr : Guard
  work : Work
  expected : Scalar
  deriving Lean.ToExpr

def Trial.machine (q : Trial) := code q.guardExpr q.work

def compare (q : Trial) (r : Final State) : Bool :=
  match r.exit.finish with
  | .normal (some _) => Harness.strict r.state.value.datum q.expected.datum
  | _ => false

def Scope (q : Trial) : Prop :=
  q.work = .typeofName → visible = none ∧
    ∀ id : Nat, AsyncNamedScope.get (AsyncNamedScope.named .direct id []) = some id

theorem scope (q : Trial) : Scope q :=
  fun _ => ⟨rfl,fun id => (private_name id).1⟩

def trial (q : Trial) (s : State) : Option State := do
  let r ← WhileLoop.run q.order q.machine [] 1 s
  if compare q r then pure r.state else none

structure Matched (q : Trial) (s : State) (t : State) : Prop where
  scope : Scope q
  ran : ∃ n r v, n ≤ 1 ∧ Execution q.order q.machine [] n s r ∧
    r.exit.finish = .normal (some v) ∧ t = r.state
  guardResult : Harness.strict t.value.datum q.expected.datum = true

theorem compare_iff {q r} : compare q r = true ↔
    (∃ v, r.exit.finish = .normal (some v)) ∧
    Harness.strict r.state.value.datum q.expected.datum = true := by
  unfold compare
  cases e : r.exit.finish with
  | normal slot =>
    cases slot with
    | none => exact ⟨(fun h => nomatch h),fun h => by obtain ⟨_,bad⟩ := h.1;cases bad⟩
    | some v => exact ⟨fun h => ⟨⟨v,rfl⟩,h⟩,And.right⟩
  | _ => exact ⟨(fun h => nomatch h),fun h => by obtain ⟨_,bad⟩ := h.1;cases bad⟩

theorem trial_iff {q s t} : trial q s = some t ↔ Matched q s t := by
  constructor
  · intro h
    obtain ⟨r,ran,h⟩ := unpack h
    obtain ⟨n,ok,steps⟩ := WhileLoop.run_iff.mp ran
    cases met : compare q r with
    | false => rw [met] at h;cases h
    | true =>
      rw [met] at h
      cases h
      obtain ⟨⟨_,normal⟩,same⟩ := compare_iff.mp met
      exact ⟨scope _,⟨n,r,_,ok,steps,normal,rfl⟩,same⟩
  · rintro ⟨_,⟨_,r,v,small,run,normal,rfl⟩,eq⟩
    have met := compare_iff.mpr ⟨⟨v,normal⟩,eq⟩
    have hit := (run.exact 1).1.mpr small
    rw [trial,hit]
    change (if compare q r then pure r.state else none) = _
    rw [met];rfl

def run : List Trial → State → Option State
  | [],s => some s
  | q::qs,s => do run qs (← trial q s)

inductive Sequence : List Trial → State → State → Prop
  | done : Sequence [] s s
  | cons : Matched q s t → Sequence qs t u → Sequence (q::qs) s u

theorem sequence_iff {qs s t} : run qs s = some t ↔ Sequence qs s t := by
  induction qs generalizing s with
  | nil => exact ⟨fun h => by cases h;exact .done,fun h => by cases h;rfl⟩
  | cons q qs ih =>
    constructor
    · intro h
      rw [run] at h
      obtain ⟨_,first,tail⟩ := unpack h
      exact .cons (trial_iff.mp first) (ih.mp tail)
    · intro h
      cases h with
      | cons a b => rw [run,trial_iff.mpr a];exact ih.mpr b

structure Program where
  initial : Scalar
  first : Trial
  rest : List Trial := []
  deriving Lean.ToExpr

def Program.start (p : Program) : State := {value := p.initial}

def check (p : Program) := (run (p.first :: p.rest) p.start).isSome
def Observed (p : Program) := ∃ t, Sequence (p.first :: p.rest) p.start t

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : run (p.first :: p.rest) p.start with
    | none => rw [eq] at h;cases h
    | some t => exact ⟨t,sequence_iff.mp eq⟩
  · rintro ⟨t,h⟩
    rw [check,sequence_iff.mpr h]
    rfl

end JsProof.Test262.WhileGuard
