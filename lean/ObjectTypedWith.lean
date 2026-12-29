import ObjectTypedRelative

/-!
The first nine steps of ECMA-262 (2025) §23.2.3.36. Convert the
arguments in sequence. Re-read the size after both conversions while
the saved length determines the negative offset and output length.
A rejected index requests RangeError rather than a generic TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Replacement
open Values

open ArraySearch (Offset truncate)
open Relative (within actual within_iff)
open Ranges (Ops)
open Outcome (after Then then_iff)

inductive Plan where
  | range
  | copy (length position : Nat) (replacement : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

def decideIndex (n : Nat) (offset : Offset) (value : Datum) (current : Option Nat) :=
  match within n offset (current.getD 0) with
  | none => Plan.range
  | some k => .copy n k value

variable {S : Type}

def convert (ops : Ops S) (n : Nat) (h : Heap S) (index value : Value) :=
  after (ops.number h index) fun x t =>
    after (ops.scalar t value) fun y u =>
      some (.normal (decideIndex n (truncate x) y (ops.check u)),u)

def plan (ops : Ops S) (h : Heap S) (index value : Value) : Option (Outcome S Plan) :=
  match ops.check h with
  | none => some (.typeError,h)
  | some n => convert ops n h index value

inductive Revalidated (n : Nat) (x : Offset) (y : Datum) (size : Option Nat) : Plan → Prop where
  | rejected : within n x (size.getD 0) = none → Revalidated n x y size .range
  | selected : actual n x = some k → size = some m → k < m →
      Revalidated n x y size (.copy n k y)

variable {n m i : Nat} {off : Offset} {v : Datum} {size : Option Nat} {p : Plan}

theorem valid_iff : decideIndex n off v size = p ↔ Revalidated n off v size p := by
  constructor
  · intro eq
    cases eq
    unfold decideIndex
    cases hit : within n off (size.getD 0) with
    | none => exact .rejected hit
    | some k =>
      obtain ⟨position,inside⟩ := within_iff.mp hit
      cases size with
      | none => exact False.elim (Nat.not_lt_zero _ inside)
      | some m => exact .selected position rfl inside
  · intro ok
    unfold decideIndex
    cases ok with
    | rejected lost => rw [lost]
    | selected position current inside =>
      rw [current,Option.getD_some,within_iff.mpr ⟨position,inside⟩]

def Converts (ops : Ops S) (n : Nat) (h : Heap S) (index value : Value) :=
  Then (ops.number h index) fun x t =>
    Then (ops.scalar t value) fun y u out =>
      ∃ p, Revalidated n (truncate x) y (ops.check u) p ∧ out = (.normal p,u)

inductive Checked (ops : Ops S) (h : Heap S) (index value : Value) : Outcome S Plan → Prop where
  | invalid : ops.check h = none → Checked ops h index value (.typeError,h)
  | valid {width : Nat} : ops.check h = some width → Converts ops width h index value out → Checked ops h index value out

variable {ops : Ops S} {h t u : Heap S} {index value err : Value} {x : Number}
  {out other : Outcome S Plan}

theorem convert_iff : convert ops n h index value = some out ↔ Converts ops n h index value out := by
  apply then_iff
  intro pos mid
  apply then_iff
  intro replacement last
  constructor
  · intro ok;cases ok;exact ⟨_,valid_iff.mp rfl,rfl⟩
  · rintro ⟨p,valid,rfl⟩
    rw [valid_iff.mpr valid]

theorem checked_iff : plan ops h index value = some out ↔ Checked ops h index value out := by
  constructor
  · intro ok
    cases start : ops.check h with
    | none => rw [plan,start] at ok;cases ok;exact .invalid start
    | some n => rw [plan,start] at ok;exact .valid start (convert_iff.mp ok)
  · intro ok
    cases ok with
    | invalid early => rw [plan,early]
    | valid early rest => rw [plan,early];exact convert_iff.mpr rest

theorem Checked.deterministic (a : Checked ops h index value out)
    (b : Checked ops h index value other) : out = other :=
  Option.some.inj ((checked_iff.mpr a).symm.trans (checked_iff.mpr b))

theorem offset_threw (size : ops.check h = some n)
    (failed : ops.number h index = some (.throwValue err,t)) :
    Checked ops h index value (.throwValue err,t) := .valid size (.thrown failed)

theorem value_threw (size : ops.check h = some n)
    (first : ops.number h index = some (.normal x,t))
    (failed : ops.scalar t value = some (.throwValue err,u)) :
    Checked ops h index value (.throwValue err,u) := .valid size (.normal first (.thrown failed))

theorem current (size : ops.check h = some n)
    (first : ops.number h index = some (.normal x,t))
    (second : ops.scalar t value = some (.normal v,u)) :
    Checked ops h index value (.normal p,u) ↔ Revalidated n (truncate x) v (ops.check u) p := by
  rw [← checked_iff,plan,size]
  dsimp only [convert,after]
  rw [first]
  dsimp only [Option.bind,Outcome.bind]
  rw [second]
  constructor
  · intro proof;cases proof;exact valid_iff.mp rfl
  · intro valid;cases valid_iff.mpr valid;rfl

theorem current_copy (ok : Checked ops h index value (.normal (.copy n i v),u)) :
    ops.check h = some n ∧ ∃ x t len, ops.number h index = some (.normal x,t) ∧
      ops.scalar t value = some (.normal v,u) ∧ actual n (truncate x) = some i ∧
      ops.check u = some len ∧ i < len := by
  cases ok with
  | valid size conversion =>
    cases conversion with
    | normal first second =>
      cases second with
      | normal call result =>
        obtain ⟨_,test,eq⟩ := result
        cases eq
        cases test with
        | selected computed current inside => exact ⟨size,_,_,_,first,call,computed,current,inside⟩

end JsProof.Objects.TypedArrays.Replacement
