import Test262TypedArrayResizeSize
import ObjectBufferCodec

/-! The default resize algorithm copies the live prefix and leaves a
zero-initialized suffix. Byte functions use zero padding outside the
current extent. Every actual read also requires a checked in-view
index. Writes touch only the selected buffer and preserve a zero block. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays DataViews TypedArrayStates TypedArraySetup

def ZeroBlock (h : Bytes) := ∀ i, h bufferId i = 0

def reallocate (b : Extent) (out : Bool × Extent) (h : Bytes) : Bytes := fun id pos =>
  if out.1 = true ∧ id = bufferId then
    if pos < min b.bytes out.2.bytes then h id pos else 0
  else h id pos

theorem retained (b t : Extent) (h : Bytes) (i : Nat) :
    (i < min b.bytes t.bytes →
      reallocate b (true,t) h bufferId i = h bufferId i) ∧
    (b.bytes ≤ i → i < t.bytes → reallocate b (true,t) h bufferId i = 0) ∧
    (∀ j, j ≠ bufferId → reallocate b (true,t) h j i = h j i) := by
  refine ⟨fun copied => ?_,fun fresh _ => ?_,fun _ other => ?_⟩
  · rw [reallocate,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left copied]
  · have low := Nat.le_trans (Nat.min_le_left b.bytes t.bytes) fresh
    rw [reallocate,ite_eq_left ⟨rfl,rfl⟩,ite_eq_right (Nat.not_lt_of_ge low)]
  · rw [reallocate,ite_eq_right (fun yes => other yes.2)]

theorem failed_frame (b : Extent) (h : Bytes) (k : Element) (req : Size) (resources : Bool)
    (failed : (resize b k req resources).1 = false) :
    (resize b k req resources).2 = b ∧
    ∀ id i, reallocate b (resize b k req resources) h id i = h id i := by
  refine ⟨refused failed,fun _ _ => ?_⟩
  rw [reallocate,failed]
  exact ite_eq_right (fun impossible => Bool.noConfusion impossible.1)

theorem zero_resize {h : Bytes} (zero : ZeroBlock h) (b : Extent) (out : Bool × Extent) :
    ZeroBlock (reallocate b out h) := by
  intro i
  rw [reallocate,zero i]
  split <;> try rfl
  split <;> rfl

-- Clamping is the identity on the zero used by this fragment.
def format : Element → Format
  | .clamped | .uint8 => .uint8
  | .int8 => .int8
  | .int16 => .int16
  | .int32 => .int32
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .float16 => .float16
  | .float32 => .float32
  | .float64 => .float64
  | .bigInt64 => .bigInt64
  | .bigUint64 => .bigUint64

def zeroValue (k : Element) : Objects.Value :=
  if (format k).big then .primitive (.big 0) else .primitive (.number .posZero)

theorem codec (k : Element) :
    (format k).width = k.bytes ∧ (format k).decode 0 = zeroValue k ∧
    (format k).encode (zeroValue k) = some (0,false) := by
  cases k <;> decide +kernel

def span (s : Setup) (k : Element) (little : Bool) (i : Nat) : Span :=
  ⟨bufferId,(s.offset + i) * k.bytes,k.bytes,little⟩

theorem within {s : Setup} {k : Element} {b i : Nat}
    (live : (s.layout k).view.Fits b) (index : i < s.count) (little : Bool) :
    (span s k little i).start + (format k).width ≤ b := by
  rw [(codec k).1]
  change (s.offset + i)*k.bytes + k.bytes ≤ b
  rw [← Nat.succ_mul, ← Nat.add_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left index _)) ((geometry ..).mp live)

theorem read_zero {s : Setup} {k : Element} {h : Bytes} {b i : Nat} (zero : ZeroBlock h)
    (fits : (s.layout k).view.Fits b) (index : i < s.count) (little : Bool) :
    (span s k little i).start + (format k).width ≤ b ∧
    (format k).decode ((span s k little i).read h) = zeroValue k := by
  refine ⟨within fits index little,?_⟩
  change (format k).decode (pack (h bufferId) little _ _) = _
  rw [pack_zero zero,(codec k).2.1]

theorem zero_store {h : Bytes} (zero : ZeroBlock h) (a : Span) :
    ZeroBlock (a.write 0 h) := by
  intro i
  rw [Span.write,zero]
  split
  · rw [octet,Nat.zero_div];rfl
  · rfl

def stores (s : Setup) (k : Element) (little : Bool) : List Nat → Bytes → Bytes
  | [], h => h
  | i :: is, h => stores s k little is ((span s k little i).write 0 h)

theorem stores_zero {h : Bytes} (zero : ZeroBlock h) (s : Setup) (k : Element)
    (little : Bool) (indices : List Nat) : ZeroBlock (stores s k little indices h) := by
  induction indices generalizing h with
  | nil => exact zero
  | cons _ _ ih => exact ih (zero_store zero _)

theorem stores_frame (h : Bytes) (s : Setup) (k : Element)
    (little : Bool) (indices : List Nat) {id : ObjectId} (other : id ≠ bufferId) (i : Nat) :
    stores s k little indices h id i = h id i := by
  induction indices generalizing h with
  | nil => rfl
  | cons j js ih =>
    rw [stores,ih]
    exact ((span s k little j).stores 0 h).outside id i (.inl other)

end JsProof.Test262.TypedArrayResize
