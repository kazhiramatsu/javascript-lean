import ObjectStringReplaceOrder

/-! ECMA-262 (2025) §22.1.3.19.1 GetSubstitution with no captures
and no named captures. Dollar followed by a digit or '<' is literal.
Every non-special pair can be consumed at once because its second
code unit is not '$'. Inserted text never re-enters the scanner. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Replacement
open Values (Text)

def reference (s q : Text) (i c : Nat) : Text :=
  if c = 36 then [36]
  else if c = 96 then s.take i
  else if c = 38 then q
  else if c = 39 then s.drop (i + q.length)
  else [36,c]

def expand (s q : Text) (i : Nat) : Text → Text
  | [] => []
  | c :: rest =>
    if c = 36 then match rest with
      | [] => [36]
      | d :: xs => reference s q i d ++ expand s q i xs
    else c :: expand s q i rest

inductive Ref (s q : Text) (i : Nat) : Nat → Text → Prop where
  | dollar : Ref s q i 36 [36]
  | before : Ref s q i 96 (s.take i)
  | matched : Ref s q i 38 q
  | after : Ref s q i 39 (s.drop (i + q.length))
  | literal : c ≠ 36 → c ≠ 96 → c ≠ 38 → c ≠ 39 → Ref s q i c [36,c]

inductive Expands (s q : Text) (i : Nat) : Text → Text → Prop where
  | endText : Expands s q i [] []
  | trailing : Expands s q i [36] [36]
  | unit : c ≠ 36 → Expands s q i rest out →
      Expands s q i (c :: rest) (c :: out)
  | pair : Ref s q i c value → Expands s q i rest out →
      Expands s q i (36 :: c :: rest) (value ++ out)

variable {s q template value : Text} {i c : Nat}

theorem reference_iff : reference s q i c = value ↔ Ref s q i c value := by
  constructor
  · intro h
    cases h
    rw [reference]
    split
    next ok => cases ok;exact .dollar
    next a =>
      split
      next ok => cases ok;exact .before
      next b =>
        split
        next ok => cases ok;exact .matched
        next d =>
          split
          next ok => cases ok;exact .after
          next e => exact .literal a b d e
  · intro ok
    cases ok with
    | literal a b d e => rw [reference,ite_eq_right a,ite_eq_right b,ite_eq_right d,ite_eq_right e]
    | _ => rfl

theorem expand_cons (s q : Text) (i c : Nat) (rest : Text) :
    expand s q i (c :: rest) =
      if c = 36 then match rest with
        | [] => [36]
        | d :: xs => reference s q i d ++ expand s q i xs
      else c :: expand s q i rest := by
  cases rest <;> rfl

theorem generates (s q : Text) (i : Nat) (template : Text) :
    Expands s q i template (expand s q i template) := by
  cases template with
  | nil => exact .endText
  | cons c rest =>
    rw [expand_cons]
    split
    next eq =>
      cases eq
      cases rest with
      | nil => exact .trailing
      | cons d xs => exact .pair (reference_iff.mp rfl) (generates s q i xs)
    next ne => exact .unit ne (generates s q i rest)

theorem expand_iff : expand s q i template = value ↔ Expands s q i template value := by
  constructor
  · intro h;cases h;exact generates ..
  · intro ok
    induction ok with
    | endText | trailing => rfl
    | unit ne _ ih => rw [expand_cons,ite_eq_right ne,ih]
    | pair ref _ ih =>
      rw [expand_cons,ite_eq_left rfl]
      dsimp only
      rw [reference_iff.mpr ref,ih]

theorem missing_capture (low : 48 ≤ c) (high : c ≤ 57) :
    reference s q i c = [36,c] :=
  reference_iff.mpr (.literal
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) low))
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt high (by decide)))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) low))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) low)))

theorem missing_named (s q : Text) (i : Nat) (rest : Text) :
    expand s q i (36 :: 60 :: rest) = 36 :: 60 :: expand s q i rest := rfl

end JsProof.Objects.Strings.Replacement
