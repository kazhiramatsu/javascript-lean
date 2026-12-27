import ObjectBufferCodec

/-! ECMA-262 (2025) §25.1.6.6 ordinary unshared resizable buffers.
The input is the nonnegative length obtained by ToIndex. The host
returns unhandled. The fresh block is zero-initialized and a prefix
of the old block is copied into it. Bytes outside a live extent
are inaccessible. The mathematical representation pads them with zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Resizable
open DataViews

structure Block where
  size : Nat
  maximum : Nat
  data : Bytes

def copyPrefix (id : ObjectId) (old next : Nat) (h : Bytes) : Bytes := fun buf i =>
  if buf = id then
    if i < min old next then h buf i else 0
  else h buf i

def resized (id : ObjectId) (b : Block) (n : Nat) : Block :=
  ⟨n,b.maximum,copyPrefix id b.size n b.data⟩

def resize (id : ObjectId) (b : Block) (n : Nat) (resources : Bool) : Bool × Block :=
  if resources && decide (n ≤ b.maximum) then (true,resized id b n) else (false,b)

inductive Resize (id : ObjectId) (b : Block) (n : Nat) : Bool → Bool × Block → Prop where
  | excessive : b.maximum < n → Resize id b n resources (false,b)
  | unavailable : n ≤ b.maximum → Resize id b n false (false,b)
  | transferred : n ≤ b.maximum → Resize id b n true (true,resized id b n)

variable {id : ObjectId} {b : Block} {n : Nat} {resources : Bool} {out : Bool × Block}

theorem resize_iff : resize id b n resources = out ↔ Resize id b n resources out := by
  rw [resize]
  constructor
  · intro done
    by_cases small : n ≤ b.maximum
    · rw [decide_eq_true small] at done
      cases resources <;> cases done
      · exact .unavailable small
      · exact .transferred small
    · rw [decide_eq_false small,Bool.and_false] at done
      cases done
      exact .excessive (Nat.lt_of_not_ge small)
  · intro done
    cases done with
    | excessive too => rw [decide_eq_false (Nat.not_le_of_gt too),Bool.and_false];rfl
    | unavailable _ => rfl
    | transferred small => rw [decide_eq_true small];rfl

theorem Resize.unique (one : Resize id b n resources out)
    (two : Resize id b n resources other) : out = other :=
  (resize_iff.mpr one).symm.trans (resize_iff.mpr two)

theorem Resize.refused (run : Resize id b n resources (false,t)) :
    t = b ∧ (n > b.maximum ∨ resources = false) := by
  cases run with
  | excessive too => exact ⟨rfl,.inl too⟩
  | unavailable _ => exact ⟨rfl,.inr rfl⟩

theorem Resize.copied (run : Resize id b n resources (true,t)) :
    resources = true ∧ n ≤ b.maximum ∧ t.size = n ∧ t.maximum = b.maximum ∧
    (∀ i, i < min b.size n → t.data id i = b.data id i) ∧
    (∀ i, b.size ≤ i → i < n → t.data id i = 0) := by
  cases run with
  | transferred small =>
    refine ⟨rfl,small,rfl,rfl,?_,?_⟩
    · intro i low
      rw [resized];dsimp only
      rw [copyPrefix,ite_eq_left rfl,ite_eq_left low]
    · intro i high _
      have order := Nat.le_trans (Nat.min_le_left b.size n) high
      rw [resized];dsimp only
      rw [copyPrefix,ite_eq_left rfl,ite_eq_right (Nat.not_lt_of_ge order)]

theorem Resize.frame (run : Resize id b n resources out) (different : j ≠ id) (i : Nat) :
    out.2.data j i = b.data j i := by
  cases run with
  | excessive _ | unavailable _ => rfl
  | transferred _ =>
    dsimp only [resized]
    rw [copyPrefix,ite_eq_right different]

-- A discarded byte cannot reappear on re-growth, even if it previously
-- contained a nonzero value.
theorem discard {x y : Block} (first : Resize id b n r (true,x))
    (second : Resize id x m u (true,y)) {i : Nat} (lo : n ≤ i) (hi : i < m) :
    y.data id i = 0 :=
  second.copied.2.2.2.2.2 i (first.copied.2.2.1.symm ▸ lo) hi

end JsProof.Objects.Resizable
