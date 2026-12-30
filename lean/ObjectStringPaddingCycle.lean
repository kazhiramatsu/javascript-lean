import ObjectStringPadding

/-! Relate StringPad's repeated full blocks and last partial block to
single-unit appends indexed by the JavaScript integer remainder.
The result includes the final position of a full copy and admits
unpaired surrogates as well as splits inside a surrogate pair. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Build
open Values (Text Number)

private theorem take_one {f : Text} (inside : j < f.length) :
    f.take (j+1) = f.take j ++ [f[j]] := by
  induction f generalizing j with
  | nil => cases inside
  | cons a f ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact congrArg (List.cons a) (ih (Nat.lt_of_succ_lt_succ inside))

theorem zero_fragment (f : Text) : fragment f 0 = [] := by
  rw [fragment,Nat.zero_div,Nat.zero_mod]
  rfl

theorem next_fragment {f : Text} (present : 0 < f.length) (i : Nat) :
    ∃ unit, f.atUnit (i % f.length) = some [unit] ∧
      fragment f (i+1) = fragment f i ++ [unit] := by
  have lt := Nat.mod_lt i present
  refine ⟨_,Text.atUnit_get lt,?_⟩
  have shape : i + 1 = (i % f.length + 1) + f.length * (i / f.length) := by
    rw [Nat.add_right_comm, Nat.mod_add_div]
  rw [fragment,fragment,List.append_assoc,← take_one lt]
  cases Nat.eq_or_lt_of_le lt with
  | inl rollover =>
    change i % f.length + 1 = f.length at rollover
    rw [rollover, Nat.add_comm f.length, ← Nat.mul_succ] at shape
    rw [shape, Nat.mul_div_cancel_left _ present,Nat.mul_mod_right,
        copies_step,rollover,List.take_length,List.take_zero,List.append_nil]
  | inr within =>
    rw [shape,Nat.add_mul_div_left _ _ present,Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt within,Nat.mod_eq_of_lt within,Nat.zero_add]

theorem loop_padding (side : Side) (s : Text) {f : Text} (present : 0 < f.length)
    (i : Nat) :
    pad side s (s.length+1+i) f = side.put s (fragment f (i+1)) := by
  rw [Nat.add_assoc,Nat.add_comm 1 i]
  have lt : s.length < s.length + (i+1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
  rw [filled _ lt (fun no => by rw [no] at present; cases present),Nat.add_sub_cancel_left]

end JsProof.Objects.Strings.Build
