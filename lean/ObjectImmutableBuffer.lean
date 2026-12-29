import ObjectTypedArrayElement

/-!
Immutable ArrayBuffer, IsImmutableBuffer and ArrayBufferCopyAndDetach.
A live private fixed-length buffer with an ordinary detach key. Resize
receives a primitive nonnegative index, transfer has no length argument.
Rejected operations preserve the same backing store. The entire Uint8
view uses the typed array witness and the physical byte reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ImmutableBuffer
open TypedArrays

structure Block where
  data : List UInt8
  immutable : Bool
  deriving Repr, DecidableEq

inductive Request where
  | resize (size : Nat)
  | transfer
  deriving Repr, DecidableEq

inductive Outcome where
  | typeError (retained : Block)
  | detached (target : Block)
  deriving Repr, DecidableEq

def operate (b : Block) : Request → Outcome
  | .resize _ => .typeError b
  | .transfer => if b.immutable then .typeError b else .detached b

inductive Effect (b : Block) : Request → Outcome → Prop where
  | missingMaximum : Effect b (.resize n) (.typeError b)
  | protectedData : b.immutable = true → Effect b .transfer (.typeError b)
  | moved : b.immutable = false → Effect b .transfer (.detached b)

theorem operation_iff {b r out} : operate b r = out ↔ Effect b r out := by
  constructor
  · rintro rfl
    cases r with
    | resize => exact .missingMaximum
    | transfer =>
      cases h : b.immutable with
      | true => simp only [operate,h,ite_true]; exact .protectedData h
      | false => simp only [operate,h,Bool.false_eq_true,ite_false]; exact .moved h
  · intro run
    cases run with
    | missingMaximum => rfl
    | protectedData ok => rw [operate,ite_eq_left ok]
    | moved ok => simp only [operate,ok,Bool.false_eq_true,ite_false]

theorem rejected_iff {b : Block} :
    (∀ r, operate b r = .typeError b) ↔ b.immutable = true := by
  constructor
  · intro h
    cases operation_iff.mp (h .transfer) with
    | protectedData ok => exact ok
  · intro ok r
    cases r with
    | resize => rfl
    | transfer => exact operation_iff.mpr (.protectedData ok)

def view (b : Block) (id buffer : ObjectId) : Fixed :=
  ⟨id,buffer,.uint8,b.data.length⟩

def bytesAt (b : Block) (buffer : ObjectId) (h : DataViews.Bytes) : DataViews.Bytes :=
  fun k i => if k = buffer then (if ok : i < b.data.length then b.data[i] else 0) else h k i

theorem outside {b : Block} {buffer k : ObjectId} (h : DataViews.Bytes)
    (other : k ≠ buffer) (i : Nat) : bytesAt b buffer h k i = h k i := by
  rw [bytesAt,ite_eq_right other]

theorem length (b : Block) (id buffer : ObjectId) :
    (view b id buffer).record.length = some b.data.length :=
  (view b id buffer).length

theorem byte_read (b : Block) (id buffer : ObjectId) (h : DataViews.Bytes)
    (little : Bool) (i : Nat) (inside : i < b.data.length) :
    ((view b id buffer).span little i).read (bytesAt b buffer h) =
      b.data[i].toNat := by
  cases little <;>
    simp only [view,Fixed.span,Element.bytes,DataViews.Span.read,DataViews.pack,bytesAt,
      Nat.mul_one,ite_true,inside,dite_true,Nat.pow_zero,
      Nat.add_zero,Nat.mul_zero,Bool.false_eq_true,ite_false]

end JsProof.Objects.ImmutableBuffer
