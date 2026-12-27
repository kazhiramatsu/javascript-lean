import ObjectStringNormalizeCanonical
import ObjectStringNormalizeCompatibility
import ObjectStringNormalizeCombining
import ObjectStringNormalizePrimary
import ObjectStringNormalizeHangul

/-! Unicode 17 immediate decompositions, canonical combining classes
and eligible primary composites. The two scalar payload tables use
keys above the code point limit, so a missing entry cannot collide
with a stored payload. Pair keys preserve both operands in order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Objects.Strings.Normalization
open Casing (Points Table Maps Entry)

def scalar (t : Table) (n : Nat) : Option Nat :=
  match t.read n with
  | [x] => if x < 0x110000 then some x else none
  | _ => none

theorem scalar_iff {t : Table} {n x upper : Nat} (valid : t.valid 0 upper = true)
    (large : 0x110000 ≤ n) : scalar t n = some x ↔ Entry t n [x] := by
  constructor
  · intro ok
    unfold scalar at ok
    split at ok
    next v found =>
      split at ok
      next lt =>
        cases ok
        have ne : t.read n ≠ [n] := by
          rw [found]
          intro eq
          cases eq
          exact (Nat.not_lt_of_ge large) lt
        exact found ▸ Table.changed ne
      next => cases ok
    next => cases ok
  · intro hit
    have bound := (Casing.bounded_cons ..).mp (hit.bounded valid)
    rw [scalar,(hit.locate valid).2.2]
    exact ite_eq_left bound.1

def ccc (n : Nat) : Nat := (scalar classes (0x110000+n)).getD 0

theorem class_found (n : Nat) (entry : Entry classes (0x110000+n) [c]) : ccc n = c := by
  rw [ccc,(scalar_iff classes_valid (Nat.le_add_right _ _)).mpr entry]
  rfl

theorem class_missing (n : Nat) (omitted : ∀ c, ¬Entry classes (0x110000+n) [c]) :
    ccc n = 0 := by
  unfold ccc
  cases hit : scalar classes (0x110000+n) with
  | none => rfl
  | some c => exact False.elim (omitted c ((scalar_iff classes_valid (Nat.le_add_right _ _)).mp hit))

def pairKey (a b : Nat) := (a+1) * 0x110000 + b

theorem pair_key_unique (hb : b < 0x110000) (hd : d < 0x110000)
    (eq : pairKey a b = pairKey c d) : a = c ∧ b = d := by
  have fst := congrArg (fun n => n / 0x110000) eq
  have snd := congrArg (fun n => n % 0x110000) eq
  dsimp only [pairKey] at fst snd
  rw [(index_parts _ hb).1,(index_parts _ hd).1] at fst
  rw [(index_parts _ hb).2,(index_parts _ hd).2] at snd
  exact ⟨Nat.succ.inj fst,snd⟩

theorem pair_key_large (a b : Nat) : 0x110000 ≤ pairKey a b := by
  rw [pairKey,Nat.succ_mul]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

def pair (a b : Nat) : Option Nat :=
  match combine a b with
  | some x => some x
  | none => scalar primary (pairKey a b)

inductive Composite (a b : Nat) : Nat → Prop where
  | syllable : combine a b = some x → Composite a b x
  | mapped : combine a b = none → Entry primary (pairKey a b) [x] → Composite a b x

theorem pair_iff : pair a b = some x ↔ Composite a b x := by
  constructor
  · intro hit
    unfold pair at hit
    split at hit
    next y known => cases hit; exact .syllable known
    next missing => exact .mapped missing ((scalar_iff primary_valid (pair_key_large a b)).mp hit)
  · intro proof
    cases proof with
    | syllable known => rw [pair,known]
    | mapped missing hit =>
      rw [pair,missing]
      exact (scalar_iff primary_valid (pair_key_large a b)).mpr hit

theorem Composite.bounded (hit : Composite a b c) : c < 0x110000 := by
  cases hit with
  | syllable ok => exact combined_bound ok
  | mapped _ ok => exact ((Casing.bounded_cons ..).mp (ok.bounded primary_valid)).1

def mapping (compat : Bool) (n : Nat) : Points :=
  match hangul n with
  | some points => points
  | none =>
    let ds := canonical.read n
    if compat = true ∧ ds = [n] then tagged.read n else ds

inductive Mapping (compat : Bool) (n : Nat) : Points → Prop where
  | syllable : hangul n = some xs → Mapping compat n xs
  | ordinary : hangul n = none → Maps canonical n xs →
      ¬ (compat = true ∧ xs = [n]) → Mapping compat n xs
  | compatibility : hangul n = none → Maps canonical n [n] →
      compat = true → Maps tagged n xs → Mapping compat n xs

theorem mapping_iff : mapping compat n = xs ↔ Mapping compat n xs := by
  constructor
  · intro ok
    unfold mapping at ok
    split at ok
    next pts hit => exact .syllable (ok ▸ hit)
    next absent =>
      dsimp only at ok
      split at ok
      next special =>
        exact .compatibility absent ((Casing.read_iff canonical_valid).mp special.2)
          special.1 ((Casing.read_iff tagged_valid).mp ok)
      next ordinary =>
        cases ok
        exact .ordinary absent (Casing.present _ _ canonical_valid) ordinary
  · intro rel
    cases rel with
    | syllable hit => rw [mapping,hit]
    | ordinary absent read normal =>
      rw [mapping,absent]
      dsimp only
      rw [(Casing.read_iff canonical_valid).mpr read,ite_eq_right normal]
    | compatibility absent read compat mapped =>
      rw [mapping,absent]
      dsimp only
      rw [(Casing.read_iff canonical_valid).mpr read,ite_eq_left ⟨compat,rfl⟩,
        (Casing.read_iff tagged_valid).mpr mapped]

theorem Mapping.bounded (hit : Mapping compat n xs) (small : n < 0x110000) :
    Casing.Bounded xs := by
  cases hit with
  | syllable ok => exact hangul_bound ok
  | ordinary _ read _ =>
    rw [← (Casing.read_iff canonical_valid).mpr read]
    exact Table.bounded canonical_valid small
  | compatibility _ _ _ read =>
    rw [← (Casing.read_iff tagged_valid).mpr read]
    exact Table.bounded tagged_valid small

end JsProof.Objects.Strings.Normalization
