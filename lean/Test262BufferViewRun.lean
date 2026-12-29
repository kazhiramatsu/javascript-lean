import Test262BufferViewTyped

/-!
Check every typed-array callback before observing the remaining closed Script.
An unsupported DataView allocation is distinct from a false result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferView
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Viewed


structure Probe where
  argument : Argument
  expected : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  batch : Option Batch
  rest : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.typed (p : Program) := p.batch.isSome
def Program.alias (p : Program) := (p.batch.map Batch.alias).getD false

def observed (b : Option Batch) : Prop :=
  match b with
  | none => True
  | some batch => batch.Executed

def continues : Option Batch → Bool
  | none => true
  | some b => decide (b.mode.answer = b.expected)

theorem continues_iff (b : Option Batch) : continues b = true ↔ observed b := by
  cases b with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some q =>
    exact ⟨fun ok => (batch_iff q).mp (of_decide_eq_true ok),
      fun ok => decide_eq_true ((batch_iff q).mpr ok)⟩

def Probe.passes (alias : Bool) (t : Probe) :=
  decide (evaluate alias t.argument = some t.expected)

inductive Checked (alias : Bool) : List Probe → Prop where
  | nil : Checked alias []
  | next {t : Probe} : evaluate alias t.argument = some t.expected →
      Checked alias rest → Checked alias (t :: rest)

theorem checked_iff {ts : List Probe} {alias : Bool} :
    ts.all (Probe.passes alias) = true ↔ Checked alias ts := by
  induction ts with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true,Probe.passes,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨one,tail⟩; exact .next one tail
    · intro ok; cases ok with | next one tail => exact ⟨one,tail⟩

def Program.count (p : Program) :=
  (p.batch.map Batch.probes).getD 0 + p.rest.length

def run (_strict : Bool) (p : Program) : Option Nat :=
  if continues p.batch && p.rest.all (Probe.passes p.alias) then some p.count else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  helper : observed p.batch
  last : Checked p.alias p.rest
  count : n = p.count

theorem run_iff {strict p n} :
    run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    · rename_i yes
      rw [Bool.and_eq_true,continues_iff,checked_iff] at yes
      exact ⟨yes.1,yes.2,(Option.some.inj ok).symm⟩
    · cases ok
  · intro success
    rw [run,success.count]
    exact ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨(continues_iff _).mpr success.helper,
      checked_iff.mpr success.last⟩)

end JsProof.Test262.BufferView
