import ObjectArrayRangePlan

/-! ECMA-262 (2025) §§7.1.5, 11.1.4, 22.1.3.1–4. Position
calculations consume ToIntegerOrInfinity's signed offset. at permits
relative indexing. The other three methods reject all negative indices.
Indices refer to UTF-16 code units, including isolated surrogates. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings
open Values (Text Datum Number)
abbrev Offset := ArraySearch.Offset

inductive Point where
  | atIndex | charAt | charCodeAt | codePointAt
  deriving Repr, Lean.ToExpr, DecidableEq

def Point.index (m : Point) (len : Nat) (n : Offset) : Option Nat :=
  match m,n with
  | .atIndex,_ | _,.natural _ => ArrayRange.index len n
  | _,_ => none

def Point.missing : Point → Datum
  | .charAt => .text []
  | .charCodeAt => .number .nan
  | _ => .undef

def Point.present (s : Text) (j : Nat) : Point → Datum
  | .atIndex | .charAt => .text ((Text.atUnit s j).getD [])
  | .charCodeAt => .number (Number.ofNat ((Text.unitAt s j).getD 0))
  | .codePointAt => .number (Number.ofNat ((Text.codePointAt s j).getD 0))

def Point.answer (m : Point) (s : Text) (n : Offset) : Datum :=
  match m.index s.length n with
  | none => m.missing
  | some j => m.present s j

variable {s : Text} {m : Point} {n : Offset} {j u v cp i : Nat}

theorem natural_index (m : Point) (len n j : Nat) :
    m.index len (.natural n) = some j ↔ n < len ∧ n = j := by
  cases m <;> exact ArrayRange.index_natural _ _ _

theorem relative_index (len n j : Nat) :
    Point.atIndex.index len (.negative n) = some j ↔ n < len ∧ len - (n+1) = j :=
  ArrayRange.index_negative _ _ _

theorem bounded (hit : m.index s.length n = some j) : j < s.length := by
  cases n with
  | natural i =>
    obtain ⟨lt,rfl⟩ := (natural_index ..).mp hit
    exact lt
  | negative i =>
    cases m
    · exact ArrayRange.index_lt (x:=.negative i) hit
    all_goals cases hit
  | _ => cases m <;> cases hit

theorem off_end (m : Point) (past : s.length ≤ i) :
    m.answer s (.natural i) = m.missing := by
  rw [Point.answer]
  cases h : m.index s.length (.natural i) with
  | none => rfl
  | some => exact False.elim (Nat.not_lt_of_ge past ((natural_index ..).mp h).1)

theorem unbounded (m : Point) (s : Text) :
    m.answer s .negInfinity = m.missing ∧ m.answer s .posInfinity = m.missing := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem negative (s : Text) (i : Nat) :
    Point.charAt.answer s (.negative i) = .text [] ∧
    Point.charCodeAt.answer s (.negative i) = .number .nan ∧
    Point.codePointAt.answer s (.negative i) = .undef := ⟨rfl,rfl,rfl⟩

theorem absolute (within : i < s.length) (m : Point) :
    m.answer s (.natural i) = m.present s i := by
  rw [Point.answer,(natural_index m _ _ _).mpr ⟨within,rfl⟩]

theorem one_unit (within : i < s.length) :
    Point.charAt.answer s (.natural i) = .text [s[i]] ∧
    Point.atIndex.answer s (.natural i) = .text [s[i]] ∧
    Point.charCodeAt.answer s (.natural i) = .number (.ofNat s[i]) := by
  rw [absolute within,absolute within,absolute within]
  simp only [Point.present,Text.atUnit_get within,Text.unitAt_get within,Option.getD_some,
    and_self]

theorem relative_unit (within : i < s.length) :
    ∃ u, Text.unitAt s (s.length-(i+1)) = some u ∧
      Point.atIndex.answer s (.negative i) = .text [u] := by
  have hit := (relative_index s.length i _).mpr ⟨within,rfl⟩
  have lt := bounded hit
  refine ⟨_,Text.unitAt_get lt,?_⟩
  rw [Point.answer,hit]
  change Datum.text ((Text.atUnit s (s.length-(i+1))).getD []) = _
  rw [Text.atUnit_get lt]
  rfl

theorem code_unit_exact (valid : Text.Valid s) (within : i < s.length) :
    (Number.ofNat s[i]).finiteUnits = some (false,s[i] * 2^1074) :=
  Number.natural_exact (Nat.le_trans (Nat.le_of_lt (Text.unitAt_valid valid (Text.unitAt_get within)))
    (by decide))

theorem code_point (valid : Text.Valid s) (within : i < s.length) :
    ∃ cp, Text.PointAt s i cp ∧
      Point.codePointAt.answer s (.natural i) = .number (.ofNat cp) ∧
      (Number.ofNat cp).finiteUnits = some (false,cp * 2^1074) := by
  rw [absolute within,Point.present]
  cases hit : Text.codePointAt s i with
  | none => exact False.elim (Nat.not_lt_of_ge (Text.codePointAt_none.mp hit) within)
  | some cp =>
    exact ⟨cp,Text.codePointAt_iff.mp hit,rfl,Number.natural_exact
      (Nat.le_trans (Nat.le_of_lt (Text.codePointAt_bound valid hit)) (by decide))⟩

theorem surrogate (a : Text.unitAt s i = some u) (b : Text.unitAt s (i+1) = some v)
    (pair : Text.SurrogatePair u v) :
    Point.charCodeAt.answer s (.natural i) = .number (.ofNat u) ∧
    Point.codePointAt.answer s (.natural i) = .number (.ofNat (Text.pairPoint u v)) := by
  have lt : i < s.length := Nat.lt_of_not_le fun past => by
    rw [Text.unitAt_none.mpr past] at a
    cases a
  rw [absolute lt,absolute lt,Point.present,Point.present,a,Text.codePointAt_pair a b pair]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Strings
