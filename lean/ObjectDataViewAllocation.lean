import ObjectDataViewConstructor

/-! ECMA-262 (2025) §25.3.2.1 steps 10–18. The allocation
operation is stateful. Both prototype getter effects and allocations
survive a failure of the second bounds check. Only the success
branch installs the view slots. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews.Construction
open TypedArrays

structure Created where
  object : ObjectId
  prototype : ObjectId
  deriving Repr, DecidableEq, Lean.ToExpr

structure View where
  created : Created
  slot : Slot
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Allocate (S : Type) := Conversion S Created
abbrev Output (S : Type) := Result S View

def Candidate.endByte (p : Candidate) :=
  p.slot.offset + if p.explicit then p.slot.fixed.getD 0 else 0

def install (p : Candidate) (a : Created) (cap : Capacity) : Except Fault View :=
  match cap with
  | .detached => .error .detachedAfter
  | .live size =>
    if p.slot.offset ≤ size then
      if p.endByte ≤ size then .ok ⟨a,p.slot⟩ else .error .finalLength
    else .error .finalOffset

def run (input : Input S) (create : Allocate S) (s : S) : Output S :=
  match beginView input s with
  | (.error e,t) => (.error e,t)
  | (.ok p,t) =>
    match create t with
    | (.error e,u) => (.error (.prototype e),u)
    | (.ok a,u) => (install p a (input.observe u p.slot.buffer),u)

inductive Installed (p : Candidate) (a : Created) : Capacity → Except Fault View → Prop where
  | detached : Installed p a .detached (.error .detachedAfter)
  | offset : n < p.slot.offset → Installed p a (.live n) (.error .finalOffset)
  | count : p.slot.offset ≤ n → n < p.endByte → Installed p a (.live n) (.error .finalLength)
  | ready : p.endByte ≤ n → Installed p a (.live n) (.ok ⟨a,p.slot⟩)

inductive Constructs (input : Input S) (create : Allocate S) (s : S) : Output S → Prop where
  | early : Begins input s (.error e,t) → Constructs input create s (.error e,t)
  | abrupt : Begins input s (.ok p,t) → create t = (.error e,u) →
      Constructs input create s (.error (.prototype e),u)
  | allocated : Begins input s (.ok p,t) → create t = (.ok a,u) →
      Installed p a (input.observe u p.slot.buffer) result →
      Constructs input create s (result,u)

variable {input : Input S} {create : Allocate S} {s t u : S} {a : Created}
  {p : Candidate} {out other : Output S} {r : Except Fault View} {cap : Capacity}

theorem installed_iff : install p a cap = r ↔ Installed p a cap r := by
  have start : p.slot.offset ≤ p.endByte := Nat.le_add_right _ _
  constructor
  · rintro rfl
    cases cap with
    | detached => exact .detached
    | live n =>
      rw [install]
      by_cases i : p.slot.offset ≤ n
      · rw [ite_eq_left i]
        by_cases j : p.endByte ≤ n
        · rw [ite_eq_left j];exact .ready j
        · rw [ite_eq_right j];exact .count i (Nat.lt_of_not_ge j)
      · rw [ite_eq_right i];exact .offset (Nat.lt_of_not_ge i)
  · intro done
    cases done with
    | detached => rfl
    | offset h => rw [install,ite_eq_right (Nat.not_le_of_gt h)]
    | count i h => rw [install,ite_eq_left i,ite_eq_right (Nat.not_le_of_gt h)]
    | ready h => rw [install,ite_eq_left (Nat.le_trans start h),ite_eq_left h]

theorem constructs_iff : run input create s = out ↔ Constructs input create s out := by
  constructor
  · rintro rfl
    rw [run]
    cases first : beginView input s with
    | mk result t =>
      cases result with
      | error e => exact .early (begins_iff.mp first)
      | ok p =>
        dsimp only
        cases made : create t with
        | mk r u =>
          cases r with
          | error e => exact .abrupt (begins_iff.mp first) made
          | ok a => exact .allocated (begins_iff.mp first) made (installed_iff.mp rfl)
  · intro done
    rw [run]
    cases done with
    | early initial => rw [begins_iff.mpr initial]
    | abrupt initial made => rw [begins_iff.mpr initial];dsimp only;rw [made]
    | allocated initial made result =>
      rw [begins_iff.mpr initial];dsimp only;rw [made];dsimp only
      rw [installed_iff.mpr result]

theorem Constructs.unique (x : Constructs input create s out)
    (y : Constructs input create s other) : out = other :=
  (constructs_iff.mpr x).symm.trans (constructs_iff.mpr y)

theorem before_prototype (initial : Begins input s (.error e,t)) (create : Allocate S) :
    run input create s = (.error e,t) := constructs_iff.mpr (.early initial)

theorem after_detach (initial : Begins input s (.ok p,t))
    (made : create t = (.ok a,u)) (gone : input.observe u p.slot.buffer = .detached) :
    run input create s = (.error .detachedAfter,u) :=
  constructs_iff.mpr (.allocated initial made (gone.symm ▸ Installed.detached))

theorem offset_excess (initial : Begins input s (.ok p,t))
    (made : create t = (.ok a,u)) (live : input.observe u p.slot.buffer = .live n)
    (bad : n < p.slot.offset) : run input create s = (.error .finalOffset,u) :=
  constructs_iff.mpr (.allocated initial made (live.symm ▸ Installed.offset bad))

theorem count_excess (initial : Begins input s (.ok p,t))
    (made : create t = (.ok a,u)) (live : input.observe u p.slot.buffer = .live n)
    (fits : p.slot.offset ≤ n) (bad : n < p.endByte) :
    run input create s = (.error .finalLength,u) :=
  constructs_iff.mpr (.allocated initial made (live.symm ▸ Installed.count fits bad))

theorem Constructs.success {v : View} (done : Constructs input create s (.ok v,u)) :
    ∃ p t n, Begins input s (.ok p,t) ∧ create t = (.ok v.created,u) ∧
      p.slot = v.slot ∧ input.observe u v.slot.buffer = .live n ∧ p.endByte ≤ n := by
  cases done with
  | @allocated p t _ a _ initial made installed =>
    generalize live : input.observe u p.slot.buffer = cap at installed
    cases installed with
    | ready small => exact ⟨p,t,_,initial,made,rfl,live,small⟩

end JsProof.Objects.DataViews.Construction
