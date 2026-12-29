import Test262AtomicCell

/-!
Fixed-length views over two distinct blocks. The first is shared and begins
at byte offset 32. The private control covers just two elements. All shared
operations reuse the same captured length and byte index for revalidation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

def kinds (big : Bool) : List Element :=
  if big then [.bigInt64,.bigUint64] else AtomicAccess.signedUnsigned

def layout (e : Element) (shared : Bool) : Witness :=
  if shared then ⟨2,⟨e,0,32,some 20⟩,.live 1024⟩ else ⟨3,⟨e,1,0,some 2⟩,.live 16⟩

def span (e : Element) (little : Bool) (i : Nat) : Span :=
  ⟨0,i*e.bytes+32,e.bytes,little⟩

def comparison (e : Element) (little : Bool) : Span :=
  ⟨1,0,e.bytes,little⟩

theorem layout_size (e : Element) :
    (layout e true).length = some 20 ∧ (layout e false).length = some 2 ∧
    32 % e.bytes = 0 ∧ 32 + 20*e.bytes ≤ 1024 ∧ 2*e.bytes ≤ 16 := by
  cases e <;> exact ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem widths (e : Element) (little : Bool) (i : Nat) :
    (span e little i).width = (format e).width ∧
    (comparison e little).width = (format e).width :=
  ⟨(TypedArrayResize.codec e).1.symm,(TypedArrayResize.codec e).1.symm⟩

theorem within (e : Element) (little : Bool) (valid : i < 20) :
    (span e little i).start + (span e little i).width ≤ 1024 ∧
    (comparison e little).start + (comparison e little).width ≤ 16 := by
  have inside := (layout_size e).2.2.2
  constructor
  · change i*e.bytes + 32 + e.bytes ≤ 1024
    rw [Nat.add_comm _ 32,Nat.add_assoc,← Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right e.bytes valid) 32) inside.1
  · change 0 + e.bytes ≤ 16
    rw [Nat.zero_add]
    exact Nat.le_trans (show e.bytes ≤ 2 * e.bytes by rw [Nat.two_mul]; exact Nat.le_add_right ..) inside.2

theorem apart (e : Element) (little : Bool) (i : Nat) :
    (span e little i).Apart (comparison e little) ∧
    (comparison e little).Apart (span e little i) :=
  ⟨.inl (of_decide_eq_true rfl),.inl (of_decide_eq_true rfl)⟩

def indexOf (n : Number) : AtomicAccess.Request Unit :=
  fun s => (AtomicAccess.numberIndex n,s)

theorem accessible (step : Step) (integer : lane e = true)
    (index : AtomicAccess.numberIndex n = .ok i) (ok : i < 20) :
    AtomicAccess.access step.operation ⟨some (layout e true),true⟩ (indexOf n) () =
      (.ok ⟨layout e true,i,i*e.bytes+32⟩,()) := by
  apply AtomicAccess.reached_iff.mpr
  exact ⟨⟨layout e true,20⟩,i,AtomicAccess.checked_iff.mpr
    ⟨rfl,(layout_size e).1,AtomicCell.accepted step integer,fun _ => rfl⟩,
    by rw [indexOf,index],ok,rfl⟩

theorem literal_index (small : i < 20) : AtomicAccess.numberIndex (.ofNat i) = .ok i :=
  AtomicAccess.numberIndex_iff.mpr
    ⟨Objects.ArraySearch.trunc_nat (Nat.le_trans (Nat.le_of_lt small) (by decide)),
      Nat.le_trans (Nat.le_of_lt small) (by decide)⟩

end JsProof.Test262.AtomicViews
