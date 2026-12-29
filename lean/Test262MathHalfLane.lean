import Test262MathExactTerms
import Test262ByteConversions

/-!
The Float16 and Float32 columns decode the original Number's direct encoding in the target format. Match each row to the exact Math call and the nearest-even relation. An undefined input is converted to NaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathHalf
open JsProof.Values JsProof.Objects
open DataViews (SmallFloat)
open ByteConversions (Table Column Field Row atIndex)

def field : SmallFloat → Field
  | .half => .float16
  | .single => .float32

theorem encode (f : SmallFloat) (x : Number) :
    (field f).format.encode (ByteConversions.input (field f) x) = some (f.encode x,x.isNaN) := by
  cases f <;> rfl

theorem decode (f : SmallFloat) (w : Nat) :
    (field f).format.decode w = .primitive (.number (f.decode w)) := by
  cases f <;> rfl

theorem row_result (f : SmallFloat) (row : Row (field f) x y) :
    ∃ n, ByteConversions.number x = some n ∧ y = .number (MathExact.compress f n) := by
  obtain ⟨n,cast,w,nan,stored,shown⟩ := row
  rw [encode] at stored
  cases stored
  rw [decode] at shown
  exact ⟨n,cast,(Value.primitive.inj shown).symm⟩

theorem converted (cast : ByteConversions.number x = some n) : MathExact.toNumber x = some n := by
  cases x <;> cases cast <;> rfl

structure Checked (f : SmallFloat) (x y : Datum) : Prop where
  input : x = .undef ∨ ∃ n, x = .number n
  narrowed : ∃ n expected result, MathExact.toNumber x = some n ∧ y = .number expected ∧
    MathExact.Computes [n] (.fround f) result ∧ MathExact.Narrowed f n result ∧
    result.sameValue expected = true

theorem checked (f : SmallFloat) (row : Row (field f) x y) : Checked f x y := by
  obtain ⟨n,cast,rfl⟩ := row_result f row
  constructor
  · cases x <;> cases cast
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩
  · have near := MathExact.narrowed f n
    exact ⟨n,_,_,converted cast,rfl,.fround near,near,(Number.sameValue_iff _ _).mpr rfl⟩

def agrees (f : SmallFloat) (x : Datum) (y : Datum) :=
  match MathExact.toNumber x, y with
  | some n, .number v => (MathExact.compress f n).sameValue v
  | _,_ => false

theorem agrees_of_row (f : SmallFloat) (row : Row (field f) x y) : agrees f x y = true := by
  obtain ⟨n,cast,rfl⟩ := row_result f row
  unfold agrees
  rw [converted cast]
  exact (Number.sameValue_iff _ _).mpr rfl

end JsProof.Test262.MathHalf
