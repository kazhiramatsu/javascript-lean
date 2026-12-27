import ObjectDataViewRules
import ObjectArraySearchWindow

/-! ECMA-262 (2025) §7.1.22 ToIndex after ToNumber. The upper
bound is inclusive and an out-of-range index throws. Clamping to
the maximum length would change which error a setter observes. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.DataViews
open Values ArraySearch

def toIndex (x : Number) : Except Error Nat :=
  match truncate x with
  | .natural n => if n ≤ limit then .ok n else .error .rangeError
  | _ => .error .rangeError

theorem toIndex_iff {x : Number} {n : Nat} :
    toIndex x = .ok n ↔ truncate x = .natural n ∧ n ≤ limit := by
  constructor
  · intro ok
    rw [toIndex] at ok
    cases index : truncate x with
    | natural m =>
      rw [index] at ok
      dsimp only at ok
      split at ok
      · rename_i small;cases ok;exact ⟨rfl,small⟩
      · cases ok
    | _ => rw [index] at ok;cases ok
  · rintro ⟨seen,small⟩;rw [toIndex,seen];exact ite_eq_left small

theorem index_natural {n : Nat} (small : n ≤ limit) :
    toIndex (Number.ofNat n) = .ok n :=
  toIndex_iff.mpr ⟨trunc_nat (Nat.le_trans small (by decide)),small⟩

theorem index_limit : toIndex (Number.ofNat (2^53)) = .error .rangeError := by
  rw [toIndex,trunc_nat (Nat.le_refl _)]
  exact ite_eq_right (by decide)

theorem index_negative {n : Nat} (small : n + 1 ≤ 2^53) :
    toIndex (Number.ofInt (.negSucc n)) = .error .rangeError := by
  rw [toIndex,trunc_negative small]

theorem index_special :
    toIndex .posZero = .ok 0 ∧ toIndex .negZero = .ok 0 ∧ toIndex .nan = .ok 0 ∧
    toIndex .posInfinity = .error .rangeError ∧ toIndex .negInfinity = .error .rangeError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A zero byte never depends on byte order. Model the mathematical
-- packing of a fresh byte span before selecting Number or BigInt.
abbrev Bytes := ObjectId → Nat → UInt8

def zeros : Bytes := fun _ _ => 0

def pack (readByte : Nat → UInt8) (little : Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let tail := pack readByte little (start+1) n
    let byte := (readByte start).toNat
    if little then byte + 256 * tail else byte * 256^n + tail

theorem pack_zero {bytes : Bytes} {buffer : ObjectId} (empty : ∀ j, bytes buffer j = 0)
    (little : Bool) (start count : Nat) :
    pack (bytes buffer) little start count = 0 := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [pack,ih,empty]
    cases little
    · change 0 * 256^n + 0 = 0;rw [Nat.zero_mul]
    · rfl

def zeroValue (format : Format) : Value :=
  if format.big then .primitive (.big 0) else .primitive (.number .posZero)

def readZero (bytes : Bytes) (access : Access) : Option Value := do
  guard (!access.op.write)
  guard (pack (bytes access.buffer) access.little access.position access.op.format.width = 0)
  return zeroValue access.op.format

theorem fresh_read {bytes : Bytes} {a : Access} (clean : ∀ j, bytes a.buffer j = 0)
    (reading : a.op.write = false) :
    readZero bytes a = some (zeroValue a.op.format) := by
  rw [readZero,reading,pack_zero clean];rfl

theorem no_store {bytes : Bytes} {a : Access} (store : a.op.write = true) :
    readZero bytes a = none := by rw [readZero,store];rfl

end JsProof.Objects.DataViews
