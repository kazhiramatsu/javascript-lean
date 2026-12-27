import ObjectBufferBytes

/-! ECMA-262 (2025) §§7.1.6–11, 7.1.15–16 and 25.1.3.14–18.
Integer stores truncate finite numbers toward zero. Both infinities,
NaN and both zeros store zero. BigInt values retain every input bit
until reduction modulo the format width. Signed reads reconstruct a
two's-complement value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.DataViews
open Values

def integral (x : Number) : Int :=
  match ArraySearch.truncate x with
  | .negative n => .negSucc n
  | .natural n => .ofNat n
  | _ => 0

theorem integral_special : integral .posZero = 0 ∧ integral .negZero = 0 ∧
    integral .posInfinity = 0 ∧ integral .negInfinity = 0 ∧ integral .nan = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem integral_exact {n : Int} (safe : n.natAbs ≤ 2^53) :
    integral (.ofInt n) = n := by
  cases n with
  | ofNat m =>
    change integral (.ofNat m) = Int.ofNat m
    rw [integral,ArraySearch.trunc_nat (n:=m) safe]
  | negSucc m =>
    rw [integral,ArraySearch.trunc_negative safe]

def residue (width : Nat) (x : Int) := (x % (256^width : Nat)).toNat

theorem residue_bound (width : Nat) (x : Int) : residue width x < 256^width := by
  have positive : 0 < ((256^width : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  exact (Int.toNat_lt (Int.emod_nonneg x (Int.ne_of_gt positive))).mpr
    (Int.emod_lt_of_pos x positive)

theorem residue_nat (width : Nat) (x : Int) :
    (residue width x : Int) = x % (256^width : Nat) := by
  have positive : 0 < ((256^width : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt positive))

def Format.floating : Format → Bool
  | .float16 | .float32 | .float64 => true
  | _ => false

def Format.signed : Format → Bool
  | .bigInt64 | .int8 | .int16 | .int32 => true
  | _ => false

def Format.input (f : Format) : Value → Option Int
  | .primitive (.big z) => if f.big then some z else none
  | .primitive (.number n) => if f.big || f.floating then none else some (integral n)
  | _ => none

def Format.box (f : Format) (z : Int) : Value :=
  if f.big then .primitive (.big z) else .primitive (.number (Number.ofInt z))

def Format.interpret (f : Format) (z : Int) : Int :=
  if f.signed then z.bmod (256^f.width) else z % (256^f.width : Nat)

def Format.fromWord (f : Format) (bits : Nat) : Value :=
  f.box (f.interpret (Int.ofNat bits))

theorem Format.from_residue (f : Format) (x : Int) :
    f.fromWord (residue f.width x) = f.box (f.interpret x) := by
  change f.box (f.interpret (residue f.width x)) = _
  rw [residue_nat]
  unfold Format.interpret
  cases f.signed
  · rw [Int.emod_emod];rfl
  · rw [Int.emod_bmod];rfl

theorem Format.signed_interpret {f : Format} (yes : f.signed = true) (x : Int) :
    let n : Nat := 256^f.width
    let u := x % (n : Int)
    f.interpret x = u - ((if u ≥ ((n : Int) + 1)/2 then n else 0 : Nat) : Int) := by
  dsimp only
  rw [Format.interpret,yes]
  exact Int.bmod_eq_emod _ _

theorem Format.unsigned_interpret {f : Format} (yes : f.signed = false) (x : Int) :
    f.interpret x = x % (256^f.width : Nat) := by rw [Format.interpret,yes];rfl

theorem Format.integer_exact {f : Format} (ordinary : f.big = false)
    (integer : f.floating = false) (raw : Int) : (f.interpret raw).natAbs ≤ 2^53 := by
  let n := 256^f.width
  have small : n + n ≤ 2^53 := by
    unfold n
    cases f <;> first | decide | contradiction
  have pos : 0 < (n : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have nonneg := Int.emod_nonneg raw (Int.ne_of_gt pos)
  have lo : (raw % (n : Int)).natAbs ≤ n := by
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg nonneg]
    exact Int.le_of_lt (Int.emod_lt_of_pos raw pos)
  apply Nat.le_trans _ small
  cases flag : f.signed with
  | false =>
    rw [Format.unsigned_interpret flag]
    exact Nat.le_trans lo (Nat.le_add_right _ _)
  | true =>
    rw [Format.signed_interpret flag]
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    apply Nat.add_le_add lo
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem Format.integer_read {f : Format} (ordinary : f.big = false)
    (integer : f.floating = false) (raw : Int) :
    (Number.ofInt (f.interpret raw)).finiteUnits =
      some (decide (f.interpret raw < 0),(f.interpret raw).natAbs * 2^1074) :=
  Number.int_exact (f.integer_exact ordinary integer raw)

theorem Stores.integer {span : Span} {h k : Bytes} {x : Int}
    (written : Stores span (residue span.width x) h k) {f : Format} (width : span.width = f.width) :
    f.fromWord (span.read k) = f.box (f.interpret x) := by
  rw [written.recovered,Nat.mod_eq_of_lt (residue_bound ..),width,f.from_residue]

theorem Span.integer_roundtrip (a : Span) (h : Bytes) (x : Int) {f : Format}
    (width : a.width = f.width) :
    f.fromWord (a.read (a.write (residue a.width x) h)) = f.box (f.interpret x) :=
  (a.stores _ h).integer width

end JsProof.Objects.DataViews
