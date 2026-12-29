import Test262MathSumClosePrefix

/-!
Every array assertion starts with an iterator and preserves the same observable counters. The final custom iterator is checked on its post-close heap. The two Test262Error constructor arguments are retained as source data even though the methods do not execute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

def zero : Counts := ⟨0,0,0⟩
def bigintZero : Objects.Value := .primitive (.big 0)
def plain : Objects.Value := .object 7

structure Probe where
  before : List Number
  tail : List Number
  coercions : Number
  deriving Repr, Lean.ToExpr

def Probe.slots (p : Probe) := values p.before poisoned (p.tail.map box)

def Probe.check (p : Probe) :=
  decide (p.slots.length ≤ Arrays.maxLength) && (Number.ofNat zero.coercions).sameValue p.coercions

def Probe.Ran (p : Probe) :=
  Breaks zero p.before poisoned (p.tail.map box) ∧ Number.ofNat zero.coercions = p.coercions

theorem Probe.check_iff (p : Probe) : p.check = true ↔ p.Ran := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,Number.sameValue_iff]
  exact ⟨fun ⟨size,same⟩ => ⟨breaks zero size rfl,same⟩,fun ⟨got,same⟩ => ⟨got.limit,same⟩⟩

def checks : List Probe → Bool
  | [] => true
  | x::xs => x.check && checks xs

inductive Checked : List Probe → Prop
  | nil : Checked []
  | cons : p.Ran → Checked ps → Checked (p::ps)

theorem checks_iff : checks ps = true ↔ Checked ps := by
  induction ps with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons p ps ih =>
    rw [checks,Bool.and_eq_true,Probe.check_iff,ih]
    exact ⟨fun ⟨h,t⟩ => .cons h t,fun h => by cases h with | cons head tail => exact ⟨head,tail⟩⟩

theorem Checked.member (checked : Checked ps) (has : p ∈ ps) : p.Ran := by
  induction checked with
  | nil => cases has
  | cons head _ ih => cases has with
    | head => exact head
    | tail _ m => exact ih m

structure Program where
  valueOfMessage : Text
  toStringMessage : Text
  probes : List Probe
  coercions : Number
  nextCalls : Number
  returnCalls : Number
  deriving Repr, Lean.ToExpr

def approved (p : Program) : Bool :=
  let out := (last zero).extra
  checks p.probes && ((Number.ofNat out.coercions).sameValue p.coercions &&
    ((Number.ofNat out.nextCalls).sameValue p.nextCalls &&
    (Number.ofNat out.returnCalls).sameValue p.returnCalls))

structure Runs (p : Program) : Prop where
  ordinary : Breaks zero [] plain []
  bigint : Breaks zero [] bigintZero []
  calls : Checked p.probes
  custom : Interrupt zero
  untouched : Number.ofNat (last zero).extra.coercions = p.coercions
  next : Number.ofNat (last zero).extra.nextCalls = p.nextCalls
  closed : Number.ofNat (last zero).extra.returnCalls = p.returnCalls

theorem approved_iff : approved p = true ↔ Runs p := by
  unfold approved
  dsimp only
  rw [Bool.and_eq_true,checks_iff,Bool.and_eq_true,Bool.and_eq_true,
    Number.sameValue_iff,Number.sameValue_iff,Number.sameValue_iff]
  constructor
  · rintro ⟨trace,zeroCount,next,closed⟩
    exact ⟨breaks _ (by decide) rfl,breaks _ (by decide) rfl,trace,interrupt _,zeroCount,next,closed⟩
  · intro ok
    exact ⟨ok.calls,ok.untouched,ok.next,ok.closed⟩

theorem Runs.counters (run : Runs p) :
    p.coercions = .ofNat 0 ∧ p.nextCalls = .ofNat 1 ∧ p.returnCalls = .ofNat 1 :=
  ⟨run.untouched.symm,run.next.symm,run.closed.symm⟩

end JsProof.Test262.MathSumClose
