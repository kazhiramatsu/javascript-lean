import Test262ReturnFlowCounter
import Test262CompletionsOuter

/-!
The guard on the assigned or returned value uses strict inequality and a real branch. Successful false guards skip the diagnostic constructor and complete with a present undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (V num strict flag truth)
open Completions (Scalar)

def guardCheck (actual expected : V) : TryFlow.Action Unit V :=
  TryFlow.condition .undef truth
    (fun s => some (.ok (flag (!strict actual expected)),s))
    (TryFlow.raise (.object 0)) TryFlow.empty

theorem guard_pass {actual expected} (ok : strict actual expected = true) :
    guardCheck actual expected () = some (.normal (some .undef),()) := by
  unfold guardCheck
  rw [ok]
  exact TryFlow.no_else rfl rfl

theorem guard_fail {actual expected} (bad : strict actual expected = false) :
    guardCheck actual expected () = some (.thrown (.object 0),()) := by
  unfold guardCheck
  rw [bad]
  exact TryFlow.condition_iff.mpr (.left
    (result := (.thrown (Objects.Value.object 0),())) rfl rfl rfl)

theorem guard_iff {actual expected} :
    guardCheck actual expected () = some (.normal (some .undef),()) ↔
    strict actual expected = true := by
  refine ⟨fun ok => ?_,guard_pass⟩
  cases eq : strict actual expected with
  | true => rfl
  | false => rw [guard_fail eq] at ok;cases ok

theorem counter_checks {c} (ok : CountersDone c) :
    guardCheck (num (c.first.start+1)) (num c.expected1) () = some (.normal (some .undef),()) ∧
    guardCheck (num (c.second.start+1)) (num c.expected2) () = some (.normal (some .undef),()) ∧
    guardCheck (Form.twice.result c.third.start) .undef () = some (.normal (some .undef),()) :=
  ⟨guard_pass ok.actual1,guard_pass ok.actual2,guard_pass rfl⟩

def bare : TryFlow.Action V V := leave .undef

def assigned : Option V := do
  let (.ok v,_) ← invoke .undef bare .undef | none
  pure v

theorem bare_returns :
    Invocation .undef bare .undef (.ok .undef) .undef ∧ assigned = some .undef :=
  ⟨returns rfl _,rfl⟩

def compare (expected : Scalar) := strict .undef (.primitive expected.datum)

def BareDone (expected : Scalar) :=
  Invocation .undef bare .undef (.ok .undef) .undef ∧ assigned = some .undef ∧
  guardCheck .undef (.primitive expected.datum) () = some (.normal (some .undef),())

theorem compare_iff {expected} : compare expected = true ↔ BareDone expected :=
  ⟨fun ok => ⟨bare_returns.1,bare_returns.2,guard_pass ok⟩,fun ok => guard_iff.mp ok.2.2⟩

end JsProof.Test262.ReturnFlow
