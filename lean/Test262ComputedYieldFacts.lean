import Test262ComputedYield

/-!
Each suspension consumes a yield keyword with its operand while
lowering and produces exactly one iterator result at run time. No
extra result is emitted by the transition from definitions to tests.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.YieldKeys
open Values Objects

open WithComputed (Item Assertion)

theorem Read.Lowered.length {prior src out values}
    (steps : Read.Lowered prior src out values) : src.length = out.length + values.length := by
  induction steps with
  | done => rfl
  | next piece _ ih =>
    cases piece with
    | keep _ =>
      change _ + 1 = (_ + 1) + _
      rw [Nat.succ_add]
      exact congrArg Nat.succ ih
    | yielded _ tail _ =>
      cases tail
      change Nat.succ (Nat.succ _) = Nat.succ _ + Nat.succ _
      rw [Nat.add_succ,Nat.succ_add]
      exact congrArg Nat.succ (congrArg Nat.succ ih)

theorem uses_index {a : Assertion} (ok : usesIndex a = true) :
    a.before = none ∧ ∃ name via op,
      a.actual = .access name key via op ∧ acceptsResume key .undef := by
  rw [usesIndex,Bool.and_eq_true] at ok
  refine ⟨Option.isNone_iff_eq_none.mp ok.1,?_⟩
  have hit := ok.2
  cases act : a.actual with
  | binding x => rw [act] at hit; cases hit
  | access name expr via op =>
    rw [act] at hit
    have eq : expr = key := of_decide_eq_true hit
    cases eq
    exact ⟨name,via,op,rfl,fun g => ⟨resumes g,rfl⟩⟩

def Phase.pending (checks : List Assertion) : Phase → Nat
  | .naming _ items => items.length + checks.length
  | .testing _ tests => tests.length

theorem Driver.length {subject checks phase outputs final}
    (run : Driver subject checks phase outputs final) :
    outputs.length = phase.pending checks + 1 := by
  induction run with
  | done => rfl
  | built _ _ _ ih =>
    rw [Phase.pending,List.length_nil,Nat.zero_add]
    exact ih
  | naming _ _ _ ih =>
    rw [List.length_cons,ih,Phase.pending,Phase.pending,List.length_cons,Nat.succ_add _ checks.length]
  | testing _ _ _ _ ih =>
    rw [List.length_cons,ih,Phase.pending,Phase.pending,List.length_cons]

theorem Driver.exhausted {subject checks phase outputs final}
    (run : Driver subject checks phase outputs final) :
    ∃ values, outputs = replies values := by
  induction run with
  | done => exact ⟨[],rfl⟩
  | built _ _ _ ih => exact ih
  | @naming _ _ _ _ _ n _ _ _ _ ih =>
    obtain ⟨values,rfl⟩ := ih
    exact ⟨n::values,rfl⟩
  | @testing _ _ _ _ _ _ _ n _ _ _ _ ih =>
    obtain ⟨values,rfl⟩ := ih
    exact ⟨n::values,rfl⟩

theorem Program.Passed.exact_count {p : Program} (ok : p.Passed) :
    (replies p.yielded).length = p.source.items.length + p.source.statements.length + 1 := by
  obtain ⟨_,_,_,_,_,run⟩ := ok
  exact run.length
end JsProof.Test262.Classes.YieldKeys
