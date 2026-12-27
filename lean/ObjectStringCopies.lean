import ObjectStringPositionLaws

/-! ECMA-262 (2025) §§22.1.3.17.2 and 22.1.3.18. Repeated
concatenation over UTF-16 code units. StringPad copies full blocks
and a final partial block, including a possible unpaired surrogate. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text)

inductive Side where
  | start | finish
  deriving Repr, Lean.ToExpr, DecidableEq

def copies (s : Text) : Nat → Text
  | 0 => []
  | n+1 => s ++ copies s n

def fragment (s : Text) (n : Nat) : Text :=
  copies s (n / s.length) ++ s.take (n % s.length)

def Side.put : Side → Text → Text → Text
  | .start,s,f => f ++ s
  | .finish,s,f => s ++ f

def pad (side : Side) (s : Text) (size : Nat) (f : Text) : Text :=
  if size ≤ s.length ∨ f = [] then s
  else side.put s (fragment f (size-s.length))

variable {s f : Text} {n size : Nat}

theorem copies_empty (n : Nat) : copies [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem copies_step (s : Text) (n : Nat) : copies s (n+1) = copies s n ++ s := by
  induction n with
  | zero => exact List.append_nil s
  | succ n ih =>
    change s ++ copies s (n+1) = (s ++ copies s n) ++ s
    rw [ih,List.append_assoc]

theorem copies_length (s : Text) (n : Nat) : (copies s n).length = s.length * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_step,List.length_append,ih,Nat.mul_succ]

theorem copies_valid (valid : Text.Valid s) (n : Nat) : Text.Valid (copies s n) := by
  induction n with
  | zero => exact fun _ h => nomatch h
  | succ n ih => exact Text.valid_append.mpr ⟨valid,ih⟩

theorem blocks (s f : Text) (n : Nat) :
    (s ++ f).take (s.length+n) = s ++ f.take n := by
  induction s with
  | nil => rw [List.length_nil,Nat.zero_add];rfl
  | cons u us ih =>
    rw [List.length_cons,Nat.succ_add]
    exact congrArg (List.cons u) ih

theorem fragment_exact (s : Text) (n : Nat) :
    fragment s n = (copies s (n / s.length+1)).take n := by
  have target : (copies s (n / s.length)).length + n % s.length = n := by
    rw [copies_length,Nat.div_add_mod]
  rw [fragment,copies_step,← blocks,target]

theorem fragment_length (someText : s ≠ []) (n : Nat) : (fragment s n).length = n := by
  have bound := Nat.mod_lt n (List.length_pos_iff.mpr someText)
  rw [fragment,List.length_append,copies_length,List.length_take,Nat.min_eq_left (Nat.le_of_lt bound),
    Nat.div_add_mod]

theorem fragment_valid (valid : Text.Valid s) (n : Nat) : Text.Valid (fragment s n) := by
  rw [fragment_exact]
  exact fun u mem => copies_valid valid _ u (List.mem_of_mem_take mem)

theorem filled (side : Side) (shorter : s.length < size) (present : f ≠ []) :
    pad side s size f = side.put s (fragment f (size-s.length)) :=
  ite_eq_right (fun h => h.elim (Nat.not_le_of_gt shorter) present)

theorem pad_length (side : Side) (shorter : s.length < size) (present : f ≠ []) :
    (pad side s size f).length = size := by
  rw [filled side shorter present]
  cases side with
  | start => rw [Side.put,List.length_append,fragment_length present,Nat.sub_add_cancel (Nat.le_of_lt shorter)]
  | finish =>
    rw [Side.put,List.length_append,fragment_length present,Nat.add_comm,Nat.sub_add_cancel (Nat.le_of_lt shorter)]

theorem pad_representable (side : Side) (original : Text.Representable s)
    (valid : Text.Valid f) (bound : size ≤ ArraySearch.limit) :
    Text.Representable (pad side s size f) := by
  cases Nat.lt_or_ge s.length size with
  | inr no => rw [pad,ite_eq_left (Or.inl no)];exact original
  | inl shorter =>
    by_cases empty : f = []
    · rw [pad,ite_eq_left (Or.inr empty)];exact original
    · have present := empty
      refine ⟨?_,by rw [pad_length side shorter present];exact bound⟩
      rw [filled side shorter present]
      cases side with
      | start => exact Text.valid_append.mpr ⟨fragment_valid valid _,original.1⟩
      | finish => exact Text.valid_append.mpr ⟨original.1,fragment_valid valid _⟩

end JsProof.Objects.Strings.Build
