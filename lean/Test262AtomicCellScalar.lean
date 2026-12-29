import Test262AtomicCellBytes

/-!
Integer inputs, two zeros and exact Number values. Integer and Number lanes retain their distinct kinds. Conversion rejects mismatched types and unsupported operands. A packed-word comparison is equivalent to the equality of every byte for either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects (Value)
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Op)
open TypedArrayResize (format)

inductive Scalar where
  | number (n : Int)
  | big (n : Int)
  | negativeZero
  deriving Lean.ToExpr, DecidableEq, Repr

def Scalar.value : Scalar → Objects.Value
  | .number n => .primitive (.number (.ofInt n))
  | .big n => .primitive (.big n)
  | .negativeZero => .primitive (.number .negZero)

def fits (f : Format) (z : Int) : Bool :=
  f.big || decide (z.natAbs ≤ 2^53)

def integer (f : Format) (x : Scalar) : Option Int :=
  match x with
  | .number z => if !f.big && decide (z.natAbs ≤ 2^53) then some z else none
  | .big z => if f.big then some z else none
  | .negativeZero => if f.big then none else some 0

theorem checked_integer {f x z} (ok : integer f x = some z) :
    fits f z = true ∧
    ((x.value = f.box z ∧ (f.big = true ∨ z.natAbs ≤ 2^53)) ∨
      (x = .negativeZero ∧ f.big = false ∧ z = 0)) := by
  unfold integer at ok
  cases x with
  | number n =>
    dsimp only at ok
    split at ok
    next guard =>
      cases ok
      obtain ⟨neg,exact⟩ := (Bool.and_eq_true _ _).mp guard
      have yes : f.big = false := by cases h : f.big <;> rw [h] at neg <;> cases neg
      refine ⟨Bool.or_eq_true _ _ |>.mpr (.inr exact),.inl ⟨?_,.inr (of_decide_eq_true exact)⟩⟩
      rw [Format.box,yes]
      rfl
    · cases ok
  | big n =>
    dsimp only at ok
    split at ok
    next yes =>
      cases ok
      refine ⟨Bool.or_eq_true _ _ |>.mpr (.inl yes),.inl ⟨?_,.inl yes⟩⟩
      rw [Format.box,yes]
      rfl
    · cases ok
  | negativeZero =>
    dsimp only at ok
    cases yes : f.big <;> rw [yes] at ok <;> cases ok
    exact ⟨Bool.or_eq_true _ _ |>.mpr (.inr rfl),.inr ⟨rfl,rfl,rfl⟩⟩

theorem boxed_input {f z} (kind : f.floating = false) (exact : fits f z = true) :
    f.input (f.box z) = some z := by
  cases f <;> first | rfl | solve | cases kind | exact congrArg some (Objects.DataViews.integral_exact (n:=z) (of_decide_eq_true exact))

theorem boxed_encoded {f z} (kind : f.floating = false) (exact : fits f z = true) :
    f.encode (f.box z) = some (residue f.width z,false) := by
  unfold Format.encode
  rw [kind]
  exact repack (boxed_input kind exact) rfl

theorem integer_encoded {f x z} (kind : f.floating = false) (ok : integer f x = some z) :
    f.encode x.value = some (residue f.width z,false) := by
  obtain ⟨exact,(⟨eq,_⟩|⟨rfl,big,rfl⟩)⟩ := checked_integer ok
  · rw [eq]; exact boxed_encoded kind exact
  · unfold Format.encode
    rw [kind]
    have seen : f.input Scalar.negativeZero.value = some 0 := by
      cases f <;> first | rfl | contradiction
    exact repack seen rfl

theorem decoded {f : Format} (kind : f.floating = false) (word : Nat) :
    f.decode word = f.box (f.interpret (word : Int)) := by
  cases f <;> first | rfl | cases kind

theorem byteEquality (little : Bool) (a : x < 256^w) (b : y < 256^w) :
    x = y ↔ ∀ i, i < w → octet little w x i = octet little w y i := by
  constructor
  · rintro rfl i _
    rfl
  · intro same
    let r := octet little w x
    have first : ∀ i, i < w → r (0+i) = octet little w x i := by
      intro i _
      rw [Nat.zero_add]
    have second : ∀ i, i < w → r (0+i) = octet little w y i :=
      fun i hi => (first i hi).trans (same i hi)
    have eq := (Objects.DataViews.pack_octets first).symm.trans
      (Objects.DataViews.pack_octets second)
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at eq
    exact eq

end JsProof.Test262.AtomicCell
