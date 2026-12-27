import ObjectTypedArrayElement
import Test262ByteConversions
import Test262TypedArrayResizeBytes

/-! Link numeric elements, helper column names, byte formats and fresh
typed-array slots. A SharedArrayBuffer in this fragment has four bytes.
A view covers its entire block and fresh allocation succeeds. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConversion
open Objects TypedArrays DataViews
open TypedArrayFamily (firstFresh Family)
open TypedArrayBrands (Store)
open ByteConversions (Field Row)
open Values (Datum Number)

def element : Field → Element
  | .int8 => .int8
  | .uint8 => .uint8
  | .clamped => .clamped
  | .int16 => .int16
  | .uint16 => .uint16
  | .int32 => .int32
  | .uint32 => .uint32
  | .float16 => .float16
  | .float32 => .float32
  | .float64 => .float64

theorem signature (f : Field) :
    (element f).name = f.name ++ "Array" ∧
    TypedArrayResize.format (element f) = f.format ∧
    f.format.width = (element f).bytes ∧ f.format.big = false := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩

def fields (half : Bool) : List Field :=
  [.float64,.float32] ++ (if half then [.float16] else []) ++
    [.int32,.int16,.int8,.uint32,.uint16,.uint8,.clamped]

theorem constructors (half : Bool) : (fields half).map element = Family.numeric.elements half :=
  by cases half <;> rfl

theorem numeric {f : Field} {x y : Datum} (row : Row f x y) :
    ∃ n, y = .number n := by
  obtain ⟨_,_,word,_,_,read⟩ := row
  cases f <;> cases read <;> exact ⟨_,rfl⟩

def seed : Datum → Datum
  | .number n => .number (if n.strictEqual .posZero then .ofNat 1 else .posZero)
  | _ => .number .posZero

theorem seed_nontrivial (y : Datum) : seed y ≠ y := by
  cases y with
  | number n =>
    rw [seed]
    split
    · next yes => intro bad;cases bad;cases yes
    · next no => intro bad;cases bad;exact no rfl
  | _ => intro bad;cases bad

theorem seed_survives (f : Field) (y : Datum) : Row f (seed y) (seed y) := by
  have zero : Row f (.number .posZero) (.number .posZero) :=
    ByteConversions.row_iff.mp (by cases f <;> decide +kernel)
  have one : Row f (.number (.ofNat 1)) (.number (.ofNat 1)) :=
    ByteConversions.row_iff.mp (by cases f <;> decide +kernel)
  cases y with
  | number n =>
    rw [seed]
    split
    · exact one
    · exact zero
  | _ => exact zero

structure Device where
  prior : Store
  field : Field
  shared : Bool

def Device.count (d : Device) : Nat := if d.shared then 4 / (element d.field).bytes else 1

def Device.after (d : Device) := d.prior.withArray (element d.field) d.count

def Device.array (d : Device) : Fixed :=
  ⟨(d.prior.withBuffer (element d.field) d.count).next,d.prior.next,element d.field,d.count⟩

structure Live (d : Device) : Prop where
  constructorOK : TypedArrayInstances.Created (element d.field) d.count d.prior
  nonempty : 0 < d.count
  size : d.shared = true → d.array.size = 4

theorem Live.validated (ok : Live d) :
    validate d.after.slots d.after.load (.object d.array.id) = .normal d.array.record :=
  ok.constructorOK.witness

theorem Live.later (ok : Live d) : d.array.buffer < d.after.next :=
  Nat.lt_trans ok.constructorOK.distinct.2.1 ok.constructorOK.distinct.2.2

theorem Live.fresh (ok : Live d) (first : firstFresh ≤ d.prior.next) :
    firstFresh ≤ d.after.next := Nat.le_trans first (Nat.le_of_lt ok.later)

theorem ordinary {h : Store} (fresh : firstFresh ≤ h.next) (f : Field) :
    Live ⟨h,f,false⟩ :=
  ⟨TypedArrayInstances.allocate _ _ fresh,Nat.zero_lt_one,fun bad => by cases bad⟩

structure Written (d : Device) (little : Bool) (x y : Datum) (h k : Bytes) : Prop where
  allocated : Live d
  stored : ∃ n, ByteConversions.number x = some n ∧
    SetRead d.array d.field.format little 0 (ByteConversions.input d.field n) (.primitive y) h k

variable {d : Device} {little : Bool} {x y : Datum} {h k : Bytes}

theorem Live.write (ok : Live d) (correct : Row d.field x y) (little : Bool) (h : Bytes) :
    ∃ k, Written d little x y h k := by
  obtain ⟨n,coerce,word,nan,encoded,decoded⟩ := correct
  obtain ⟨k,update⟩ := d.array.setRead little (signature d.field).2.2.1
    (i := 0) ok.nonempty encoded decoded h
  exact ⟨k,ok,n,coerce,update⟩

theorem Written.read (ok : Written d little x y h k) :
    d.array.get d.field.format little 0 k = .primitive y := by
  obtain ⟨_,_,update⟩ := ok.stored
  exact update.observed

theorem Written.distinct (ok : Written d little x y h k) {a : Device}
    (separate : a.array.buffer ≠ d.array.buffer) :
    a.array.get a.field.format little 0 k = a.array.get a.field.format little 0 h := by
  obtain ⟨_,_,update⟩ := ok.stored
  exact update.distinct separate _ _

end JsProof.Test262.TypedArrayConversion
