import TextValue

/-! ECMA-262 (2025) §§7.2.7, 11.1.4 and 22.1.3.31. A valid
code-unit list may contain unpaired surrogates. The inductive
repair relation distinguishes such a unit from the first half
of a pair. The executable scan retains both halves of a pair. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Unicode
open Values (Text)
open Values.Text (SurrogatePair)

abbrev Surrogate (u : Nat) : Prop := 0xD800 ≤ u ∧ u < 0xE000

def alone (u : Nat) := if Surrogate u then 0xfffd else u

def repair : Text → Text
  | [] => []
  | [u] => [alone u]
  | u :: v :: rest =>
    if SurrogatePair u v then u :: v :: repair rest else alone u :: repair (v :: rest)

def wellFormed (s : Text) := decide (repair s = s)

inductive Formed : Text → Prop where
  | empty : Formed []
  | plain : ¬Surrogate u → Formed xs → Formed (u :: xs)
  | pair : SurrogatePair u v → Formed xs → Formed (u :: v :: xs)

inductive Repairs : Text → Text → Prop where
  | empty : Repairs [] []
  | single : (∀ v ys, xs = v :: ys → ¬SurrogatePair u v) → Repairs xs out →
      Repairs (u :: xs) (alone u :: out)
  | pair : SurrogatePair u v → Repairs xs out → Repairs (u :: v :: xs) (u :: v :: out)

variable {u v : Nat} {xs ys out : Text}

theorem lead (pair : SurrogatePair u v) : Surrogate u :=
  ⟨pair.1,Nat.lt_trans pair.2.1 (by decide)⟩

theorem recover {x y a b radix : Nat} (hx : a ≤ x) (hy : b ≤ y) (pos : 0 < radix)
    (small : y-b < radix) :
    [((x-a) * radix + (y-b)) / radix + a,((x-a) * radix + (y-b)) % radix + b] = [x,y] := by
  rw [Nat.add_comm ((x-a) * radix),Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.sub_add_cancel hx,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,Nat.sub_add_cancel hy]

theorem encode_pair (pair : SurrogatePair u v) :
    Text.encode (Text.pairPoint u v) = [u,v] := by
  have high := (Text.pairPoint_range pair).1
  have lifted : v - 0xdc00 + 0xdc00 < 0x400 + 0xdc00 := by
    rw [Nat.sub_add_cancel pair.2.2.1]
    exact pair.2.2.2
  have tail := Nat.lt_of_add_lt_add_right lifted
  rw [Text.encode,ite_eq_right (Nat.not_lt.mpr high),Text.pairPoint,Nat.add_sub_cancel]
  exact recover pair.1 pair.2.2.1 (by decide) tail

theorem paired (pair : SurrogatePair u v) (rest : Text) :
    Text.codePointAt (u :: v :: rest) 0 = some (Text.pairPoint u v) ∧
      Text.encode (Text.pairPoint u v) = [u,v] :=
  ⟨Text.codePointAt_pair rfl rfl pair,encode_pair pair⟩

theorem single_point (ok : ∀ v ys, xs = v :: ys → ¬SurrogatePair u v) :
    Text.codePointAt (u :: xs) 0 = some u := by
  apply Text.codePointAt_unit rfl
  intro v hit
  cases xs with
  | nil => cases hit
  | cons x rest => cases hit;exact ok _ _ rfl

theorem repairs : ∀ s : Text, Repairs s (repair s)
  | [] => .empty
  | [u] => .single (fun _ _ h => nomatch h) .empty
  | u :: v :: xs => by
    rw [repair]
    split
    next yes => exact .pair yes (repairs xs)
    next no => exact .single (by intro _ _ eq;cases eq;exact no) (repairs (v :: xs))

theorem repair_single (no : ∀ v ys, xs = v :: ys → ¬SurrogatePair u v) :
    repair (u :: xs) = alone u :: repair xs := by
  cases xs with
  | nil => rfl
  | cons v rest => rw [repair,ite_eq_right (no v rest rfl)]

theorem repair_iff : repair xs = out ↔ Repairs xs out := by
  constructor
  · rintro rfl;exact repairs _
  · intro ok
    induction ok with
    | empty => rfl
    | single no _ tail => rw [repair_single no,tail]
    | pair yes _ tail => rw [repair,ite_eq_left yes,tail]

theorem deterministic (a : Repairs xs out) (b : Repairs xs ys) : out = ys :=
  (repair_iff.mpr a).symm.trans (repair_iff.mpr b)

theorem Repairs.size (ok : Repairs xs out) : out.length = xs.length := by
  induction ok with
  | empty => rfl
  | single _ _ ih => exact congrArg Nat.succ ih
  | pair _ _ ih => exact congrArg Nat.succ (congrArg Nat.succ ih)

theorem isolated (u : Nat) : ¬Surrogate (alone u) := by
  rw [alone]
  split
  · decide
  · assumption

theorem Repairs.formed (ok : Repairs xs out) : Formed out := by
  induction ok with
  | empty => exact .empty
  | single _ _ ih => exact .plain (isolated _) ih
  | pair yes _ ih => exact .pair yes ih

theorem Formed.fixed (ok : Formed xs) : repair xs = xs := by
  induction ok with
  | empty => rfl
  | plain no _ ih =>
    rw [repair_single (fun _ _ _ pair => no (lead pair)),alone,ite_eq_right no,ih]
  | pair yes _ ih => rw [repair,ite_eq_left yes,ih]

theorem wellFormed_iff : wellFormed xs = true ↔ Formed xs := by
  rw [wellFormed,decide_eq_true_eq]
  exact ⟨fun same => (repair_iff.mp same).formed,Formed.fixed⟩

theorem idempotent (xs : Text) : repair (repair xs) = repair xs :=
  (repairs xs).formed.fixed

theorem valid_cons : Text.Valid (u :: xs) ↔ u < 65536 ∧ Text.Valid xs := by
  change Text.Valid ([u] ++ xs) ↔ _
  rw [Text.valid_append,Text.valid_singleton]

theorem Repairs.valid (ok : Repairs xs out) (valid : Text.Valid xs) : Text.Valid out := by
  induction ok with
  | empty => exact valid
  | single _ _ ih =>
    obtain ⟨bound,rest⟩ := valid_cons.mp valid
    refine valid_cons.mpr ⟨?_,ih rest⟩
    rw [alone]
    split
    · decide
    · exact bound
  | pair _ _ ih =>
    obtain ⟨a,tail⟩ := valid_cons.mp valid
    obtain ⟨b,rest⟩ := valid_cons.mp tail
    exact valid_cons.mpr ⟨a,valid_cons.mpr ⟨b,ih rest⟩⟩

theorem representable (valid : Text.Representable xs) :
    Text.Representable (repair xs) :=
  ⟨(repairs xs).valid valid.1,(repairs xs).size ▸ valid.2⟩

end JsProof.Objects.Strings.Unicode
