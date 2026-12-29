import Test262BufferCopyCell

/-!
A compact certificate of the exact nested schedule. All four source makers are callable in this fragment. The index -1 supplies undefined, followed by all integers from zero through the original size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews

structure Program where
  n : Nat
  longer : Option (List Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Row where
  maker : Maker
  arg : Option Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.inputs (p : Program) : List (Option Nat) :=
  match p.longer with
  | none => none :: (List.range (p.n + 1)).map some
  | some ks => ks.map some

def Program.block (p : Program) (m : Maker) := p.inputs.map (Row.mk m)

def Program.schedule (p : Program) :=
  p.block .fixed ++ p.block .resizable ++ p.block .shrunk ++ p.block .grown

def Program.large (p : Program) := p.longer.isSome

def Program.sized (p : Program) :=
  decide (p.n ≤ 255 ∧ (p.n / 2) * 2 = p.n ∧ p.inputs.length > 0 ∧ p.inputs.length < 2^32)

def eligible (p : Program) (r : Row) :=
  let k := r.arg.getD p.n
  decide (k ≤ ArraySearch.limit ∧ (if p.large then p.n < k else k ≤ p.n))

theorem eligible_iff (p : Program) (r : Row) :
    eligible p r = true ↔ Lengths p.large p.n r.arg := by
  rw [eligible]
  exact decide_eq_true_iff

/-- Every scheduled invocation must terminate and every permitted
allocation and store derivation must discharge the six observations. -/
structure Checked (p : Program) (r : Row) : Prop where
  bounds : Lengths p.large p.n r.arg
  existsRun : ∀ le, ∃ h saved after old target,
    Cell p.large p.n r.maker r.arg le h saved after old target
  verifies : ∀ le h saved after old target,
    Cell p.large p.n r.maker r.arg le h saved after old target →
    Verified p.large p.n r.arg le after old target

inductive Visits (p : Program) : List Row → Prop where
  | done : Visits p []
  | step : Checked p r → Visits p rs → Visits p (r::rs)

theorem visits_iff (p : Program) (sized : Sized p.n) (rs : List Row) :
    rs.all (eligible p) = true ↔ Visits p rs := by
  induction rs with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,eligible_iff,ih]
    constructor
    · rintro ⟨ok,next⟩
      exact .step ⟨ok,fun le => complete r.maker le sized ok,
        fun _ _ _ _ _ _ cell => cell.verifies sized⟩ next
    · intro visited
      cases visited with
      | step ok more => exact ⟨ok.bounds,more⟩

theorem Visits.checked {p rs r} (steps : Visits p rs) (seen : r ∈ rs) : Checked p r := by
  induction steps with
  | done => cases seen
  | step ok _ ih =>
    cases seen with
    | head => exact ok
    | tail _ later => exact ih later

def run (_strict : Bool) (p : Program) : Option (List Row) :=
  if p.sized && p.schedule.all (eligible p) then some p.schedule else none

structure Runs (_strict : Bool) (p : Program) (rs : List Row) : Prop where
  sized : Sized p.n
  length : p.inputs.length > 0 ∧ p.inputs.length < 2^32
  order : rs = p.schedule
  steps : Visits p rs

theorem run_iff {mode p rs} : run mode p = some rs ↔ Runs mode p rs := by
  rw [run]
  constructor
  · intro hit
    split at hit
    · rename_i ok
      obtain ⟨size,valid⟩ := (Bool.and_eq_true _ _).mp ok
      obtain ⟨a,b,c⟩ := of_decide_eq_true size
      have within : Sized p.n := ⟨a,b⟩
      cases hit
      exact ⟨within,c,rfl,(visits_iff p within _).mp valid⟩
    · cases hit
  · rintro ⟨size,len,rfl,steps⟩
    apply ite_eq_left
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (And.intro size.1 (And.intro size.2 len)),
      (visits_iff p size _).mpr steps⟩

theorem Runs.count {mode p rs} (ok : Runs mode p rs) : rs.length = p.inputs.length * 4 := by
  rw [ok.order,Program.schedule]
  simp only [List.length_append,Program.block,List.length_map]
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_one]

end JsProof.Test262.BufferCopy
