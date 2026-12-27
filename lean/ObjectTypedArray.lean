import ObjectModel

/-! ECMA-262 (2025) §§10.1.15, 10.4.5.10–14 and 23.2.4.4.
The slot map and buffer observation are independent of ordinary
properties. A witness caches a single observed byte length. A detached
buffer differs from a live empty one. Fixed lengths are in elements,
with the corresponding byte length determined by the element type.
No shared-memory order or allocation policy is inferred here. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.TypedArrays

inductive Element where
  | int8 | uint8 | clamped | int16 | uint16 | int32 | uint32
  | float16 | float32 | float64 | bigInt64 | bigUint64
  deriving Repr, DecidableEq, Lean.ToExpr

def Element.name : Element → String
  | .int8 => "Int8Array"
  | .uint8 => "Uint8Array"
  | .clamped => "Uint8ClampedArray"
  | .int16 => "Int16Array"
  | .uint16 => "Uint16Array"
  | .int32 => "Int32Array"
  | .uint32 => "Uint32Array"
  | .float16 => "Float16Array"
  | .float32 => "Float32Array"
  | .float64 => "Float64Array"
  | .bigInt64 => "BigInt64Array"
  | .bigUint64 => "BigUint64Array"

def Element.bytes : Element → Nat
  | .int8 | .uint8 | .clamped => 1
  | .int16 | .uint16 | .float16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .float64 | .bigInt64 | .bigUint64 => 8

theorem Element.positive (element : Element) : 0 < element.bytes := by cases element <;> decide

structure View where
  element : Element
  buffer : ObjectId
  offset : Nat
  fixed : Option Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Capacity where
  | detached
  | live (bytes : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Witness where
  id : ObjectId
  view : View
  capacity : Capacity
  deriving Repr, DecidableEq, Lean.ToExpr

def View.endOffset (v : View) (bytes : Nat) : Nat :=
  match v.fixed with
  | some count => v.offset + count * v.element.bytes
  | none => bytes

def View.Fits (v : View) (bytes : Nat) : Prop :=
  v.offset ≤ bytes ∧ v.endOffset bytes ≤ bytes

def Witness.outOfBounds (w : Witness) : Bool :=
  match w.capacity with
  | .detached => true
  | .live n => decide (n < w.view.offset ∨ n < w.view.endOffset n)

def Witness.length (w : Witness) : Option Nat := do
  let .live n := w.capacity | none
  guard (!w.outOfBounds)
  return w.view.fixed.getD ((n-w.view.offset) / w.view.element.bytes)

def Witness.byteLength (w : Witness) : Nat :=
  (w.length.getD 0) * w.view.element.bytes

def Witness.byteOffset (w : Witness) : Nat :=
  if w.outOfBounds then 0 else w.view.offset

variable {i : ObjectId} {v : View} {n count : Nat} {w : Witness}

theorem live_iff :
    (Witness.mk i v (.live n)).outOfBounds = false ↔ v.Fits n := by
  change decide (n < v.offset ∨ n < v.endOffset n) = false ↔ _
  rw [decide_eq_false_iff_not,not_or,Nat.not_lt,Nat.not_lt]
  exact Iff.rfl

theorem fixed_iff (fixed : v.fixed = some count) :
    v.Fits n ↔ v.offset + count * v.element.bytes ≤ n := by
  rw [View.Fits,View.endOffset,fixed]
  exact ⟨fun ok => ok.2,fun bound => ⟨Nat.le_trans (Nat.le_add_right _ _) bound,bound⟩⟩

theorem tracking_iff (tracks : v.fixed = none) : v.Fits n ↔ v.offset ≤ n := by
  rw [View.Fits,View.endOffset,tracks]
  exact ⟨fun ok => ok.1,fun bound => ⟨bound,Nat.le_refl _⟩⟩

theorem at_end (zero : v.fixed = some 0) :
    (Witness.mk i v (.live v.offset)).outOfBounds = false := by
  apply live_iff.mpr
  rw [fixed_iff zero,Nat.zero_mul,Nat.add_zero]
  exact Nat.le_refl _

theorem fits_larger {m : Nat} (fits : v.Fits n) (grows : n ≤ m) : v.Fits m := by
  cases f : v.fixed with
  | none => exact (tracking_iff f).mpr (Nat.le_trans fits.1 grows)
  | some k => exact (fixed_iff f).mpr (Nat.le_trans ((fixed_iff f).mp fits) grows)

theorem live_length (fits : v.Fits n) :
    (Witness.mk i v (.live n)).length =
      some (v.fixed.getD ((n-v.offset) / v.element.bytes)) := by
  unfold Witness.length
  dsimp only
  rw [live_iff.mpr fits]
  rfl

theorem tracking_length (tracks : v.fixed = none) (inside : v.offset ≤ n) :
    (Witness.mk i v (.live n)).length = some ((n-v.offset) / v.element.bytes) := by
  rw [live_length ((tracking_iff tracks).mpr inside),tracks]
  rfl

theorem bytes_in_bounds (fits : v.Fits n) :
    v.offset + (Witness.mk i v (.live n)).byteLength ≤ n := by
  rw [Witness.byteLength,live_length fits]
  cases f : v.fixed with
  | some k => exact (fixed_iff f).mp fits
  | none =>
    have small := Nat.div_mul_le_self (n-v.offset) v.element.bytes
    exact Nat.le_trans (Nat.add_le_add_left small v.offset) (Nat.le_of_eq (Nat.add_sub_of_le fits.1))

theorem out_of_bounds (bad : w.outOfBounds = true) :
    w.length = none ∧ w.byteLength = 0 ∧ w.byteOffset = 0 := by
  have empty : w.length = none := by
    rw [Witness.length]
    cases w.capacity with
    | detached => rfl
    | live n => dsimp only;rw [bad];rfl
  rw [Witness.byteLength,empty,Witness.byteOffset,ite_eq_left bad]
  exact ⟨rfl,Nat.zero_mul _,rfl⟩

abbrev Slots := ObjectId → Option View
abbrev Observe := ObjectId → Capacity

def read (slots : Slots) : Value → Option (ObjectId × View)
  | .object id => (slots id).map (fun view => (id,view))
  | _ => none

def witness (load : Observe) (id : ObjectId) (view : View) : Witness :=
  ⟨id,view,load view.buffer⟩

def validate (slots : Slots) (load : Observe) (receiver : Value) : Completion Witness :=
  match read slots receiver with
  | none => .typeError
  | some (id,view) =>
    let w := witness load id view
    if w.outOfBounds then .typeError else .normal w

variable {slots : Slots} {load : Observe} {receiver : Value}

theorem read_iff : read slots receiver = some (i,v) ↔
    receiver = .object i ∧ slots i = some v := by
  cases receiver with
  | object id =>
    rw [read]
    cases hit : slots id with
    | none =>
      constructor
      · intro eq;cases eq
      · rintro ⟨eq,present⟩;cases eq;rw [hit] at present;cases present
    | some view =>
      constructor
      · intro eq;cases eq;exact ⟨rfl,hit⟩
      · rintro ⟨eq,present⟩;cases eq;rw [hit] at present;cases present;rfl
  | _ => exact ⟨(fun eq => by cases eq),by rintro ⟨eq,_⟩;cases eq⟩

theorem missing_slot (bad : read slots receiver = none) (load : Observe) :
    validate slots load receiver = .typeError := by rw [validate,bad]

theorem read_present (ok : slots i = some v) (load : Observe) :
    validate slots load (.object i) =
      if (witness load i v).outOfBounds then .typeError else .normal (witness load i v) := by
  rw [validate,read_iff.mpr ⟨rfl,ok⟩]

theorem accepted_iff : validate slots load receiver = .normal w ↔
    ∃ i v n, receiver = .object i ∧ slots i = some v ∧ load v.buffer = .live n ∧
      v.Fits n ∧ w = ⟨i,v,.live n⟩ := by
  constructor
  · intro ok
    cases found : read slots receiver with
    | none => rw [missing_slot found] at ok;cases ok
    | some pair =>
      obtain ⟨id,view⟩ := pair
      obtain ⟨rfl,present⟩ := read_iff.mp found
      rw [read_present present,witness] at ok
      cases capacity : load view.buffer with
      | detached => rw [capacity] at ok;cases ok
      | live size =>
        rw [capacity] at ok
        cases outside : (Witness.mk id view (.live size)).outOfBounds with
        | false => rw [outside] at ok;cases ok;exact ⟨_,_,_,rfl,present,capacity,live_iff.mp outside,rfl⟩
        | true => rw [outside] at ok;cases ok
  · rintro ⟨id,view,size,rfl,present,capacity,fits,rfl⟩
    rw [read_present present,witness,capacity,live_iff.mpr fits]
    rfl

theorem rejected_iff : validate slots load receiver = .typeError ↔
    read slots receiver = none ∨
    ∃ i v, read slots receiver = some (i,v) ∧ (witness load i v).outOfBounds = true := by
  constructor
  · intro bad
    cases found : read slots receiver with
    | none => exact .inl rfl
    | some pair =>
      obtain ⟨id,view⟩ := pair
      rw [validate,found] at bad
      cases outside : (witness load id view).outOfBounds with
      | true => exact .inr ⟨_,_,rfl,outside⟩
      | false => dsimp only at bad;rw [outside] at bad;cases bad
  · rintro (none | ⟨id,view,seen,outside⟩)
    · exact missing_slot none _
    · rw [validate,seen]
      dsimp only
      rw [ite_eq_left outside]

theorem unchanged (newSlots : Slots) (newLoad : Observe)
    (slot : read newSlots receiver = read slots receiver)
    (size : ∀ i v, read slots receiver = some (i,v) → newLoad v.buffer = load v.buffer) :
    validate newSlots newLoad receiver = validate slots load receiver := by
  rw [validate,validate,slot]
  cases seen : read slots receiver with
  | none => rfl
  | some pair =>
    obtain ⟨id,view⟩ := pair
    dsimp only [witness]
    rw [size id view seen]

end JsProof.Objects.TypedArrays
