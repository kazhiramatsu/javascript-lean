import ObjectTypedArray

/-! ECMA-262 (2025) §§25.3.1.2–6. A separate DataView slot namespace
reuses the byte-capacity witness calculation for a byte-wide view.
Addresses are allowed to be unaligned. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews
open TypedArrays (Capacity Element)

inductive Format where
  | bigInt64 | bigUint64 | float16 | float32 | float64
  | int8 | int16 | int32 | uint8 | uint16 | uint32
  deriving Repr, DecidableEq, Lean.ToExpr

def Format.element : Format → Element
  | .bigInt64 => .bigInt64
  | .bigUint64 => .bigUint64
  | .float16 => .float16
  | .float32 => .float32
  | .float64 => .float64
  | .int8 => .int8
  | .int16 => .int16
  | .int32 => .int32
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32

def Format.width (f : Format) : Nat := f.element.bytes

def Format.big : Format → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

theorem Format.bounds (f : Format) : 0 < f.width ∧ f.width ≤ 8 :=
  ⟨f.element.positive,by cases f <;> decide⟩

structure Operation where
  write : Bool
  format : Format
  deriving Repr, DecidableEq, Lean.ToExpr

structure Slot where
  buffer : ObjectId
  offset : Nat
  fixed : Option Nat
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Slots := ObjectId → Option Slot

def read (slots : Slots) : Value → Option (ObjectId × Slot)
  | .object i => (slots i).map (fun v => (i,v))
  | _ => none

def Slot.bytes (v : Slot) : TypedArrays.View := ⟨.uint8,v.buffer,v.offset,v.fixed⟩

def Slot.witness (v : Slot) (id : ObjectId) (cap : Capacity) : TypedArrays.Witness :=
  ⟨id,v.bytes,cap⟩

def Slot.size (v : Slot) (id : ObjectId) (cap : Capacity) : Option Nat :=
  (v.witness id cap).length

variable {id : ObjectId} {v : Slot} {count n : Nat} {cap : Capacity}

theorem read_iff {slots : Slots} {receiver : Value} :
    read slots receiver = some (id,v) ↔ receiver = .object id ∧ slots id = some v := by
  cases receiver with
  | object i =>
    rw [read]
    cases hit : slots i with
    | none =>
      constructor
      · intro eq;cases eq
      · rintro ⟨eq,right⟩;cases eq;rw [hit] at right;cases right
    | some view =>
      constructor
      · intro eq;cases eq;exact ⟨rfl,hit⟩
      · rintro ⟨eq,right⟩;cases eq;rw [right] at hit;cases hit;rfl
  | _ => constructor <;> intro bad <;> first | cases bad.1 | cases bad

theorem size_iff :
    v.size id cap = some n ↔ ∃ bytes, cap = .live bytes ∧ v.bytes.Fits bytes ∧
      n = v.fixed.getD (bytes - v.offset) := by
  cases cap with
  | detached =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad,_⟩;cases bad
  | live bytes =>
    have formula (ok : v.bytes.Fits bytes) :
        v.size id (.live bytes) = some (v.fixed.getD (bytes - v.offset)) := by
      rw [Slot.size,Slot.witness,TypedArrays.live_length ok]
      change some (v.fixed.getD ((bytes - v.offset) / 1)) = _
      rw [Nat.div_one]
    constructor
    · intro ok
      have inside : v.bytes.Fits bytes := by
        apply (TypedArrays.live_iff (i := id)).mp
        cases bound : (TypedArrays.Witness.mk id v.bytes (.live bytes)).outOfBounds with
        | false => rfl
        | true =>
          have miss := (TypedArrays.out_of_bounds bound).1
          rw [Slot.size,Slot.witness,miss] at ok
          cases ok
      exact ⟨_,rfl,inside,Option.some.inj (ok.symm.trans (formula inside))⟩
    · rintro ⟨_,eq,fit,rfl⟩;cases eq;exact formula fit

theorem fixed_size (known : v.fixed = some count) (bound : v.offset + count ≤ n) :
    v.size id (.live n) = some count := by
  have fits : v.bytes.Fits n := by
    apply (TypedArrays.fixed_iff (v := v.bytes) (count := count) known).mpr
    change v.offset + count * 1 ≤ n
    rw [Nat.mul_one];exact bound
  exact size_iff.mpr ⟨_,rfl,fits,by rw [known];rfl⟩

theorem tracking_size (auto : v.fixed = none) (valid : v.offset ≤ n) :
    v.size id (.live n) = some (n - v.offset) := by
  have fits : v.bytes.Fits n :=
    (TypedArrays.tracking_iff (v := v.bytes) auto).mpr valid
  exact size_iff.mpr ⟨_,rfl,fits,by rw [auto];rfl⟩

theorem size_bound (ok : v.size id cap = some count) :
    ∃ bytes, cap = .live bytes ∧ v.offset + count ≤ bytes := by
  obtain ⟨bytes,rfl,fit,_⟩ := size_iff.mp ok
  have bound := TypedArrays.bytes_in_bounds (i := id) fit
  rw [Slot.size,Slot.witness] at ok
  rw [TypedArrays.Witness.byteLength,ok] at bound
  change v.offset + count * 1 ≤ bytes at bound
  rw [Nat.mul_one] at bound
  exact ⟨bytes,rfl,bound⟩

inductive Error where
  | typeError | rangeError | thrown (value : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Failure where
  | brand
  | index (cause : Error)
  | value (cause : Error)
  | bounds
  | range
  deriving Repr, DecidableEq, Lean.ToExpr

def Failure.error : Failure → Error
  | .brand | .bounds => .typeError
  | .index e | .value e => e
  | .range => .rangeError

def locate (v : Slot) (id : ObjectId) (cap : Capacity) (op : Operation) (i : Nat) :
    Except Failure Nat :=
  match v.size id cap with
  | none => .error .bounds
  | some size => if i + op.format.width ≤ size then .ok (v.offset + i) else .error .range

variable {i atByte : Nat} {op : Operation}

theorem located_iff :
    locate v id cap op i = .ok atByte ↔
      ∃ size, v.size id cap = some size ∧ i + op.format.width ≤ size ∧ atByte = v.offset + i := by
  constructor
  · intro hit
    rw [locate] at hit
    cases good : v.size id cap with
    | none => rw [good] at hit;cases hit
    | some size =>
      rw [good] at hit
      dsimp only at hit
      split at hit
      · rename_i valid;cases hit;exact ⟨_,rfl,valid,rfl⟩
      · cases hit
  · rintro ⟨size,good,valid,rfl⟩
    rw [locate,good];exact ite_eq_left valid

theorem span_safe (hit : locate v id cap op i = .ok atByte) :
    ∃ bytes, cap = .live bytes ∧ v.offset ≤ atByte ∧ atByte + op.format.width ≤ bytes := by
  obtain ⟨_,sized,bound,rfl⟩ := located_iff.mp hit
  obtain ⟨_,live,upper⟩ := size_bound sized
  exact ⟨_,live,Nat.le_add_right _ _,by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left bound _) upper⟩

theorem detached (v : Slot) (id : ObjectId) (op : Operation) (i : Nat) :
    locate v id .detached op i = .error .bounds := rfl

theorem out_of_range (known : v.size id cap = some count) (bad : count < i + op.format.width) :
    locate v id cap op i = .error .range := by
  rw [locate,known];exact ite_eq_right (Nat.not_le.mpr bad)

end JsProof.Objects.DataViews
