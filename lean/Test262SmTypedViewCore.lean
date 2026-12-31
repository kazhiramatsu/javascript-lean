import Test262SmTypedAcrossView
import Test262SmTypedCell

/-! Zeroed storage and width bounds used by both sorting and iterator proofs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262
open Objects
open Objects.TypedArrays (Element)

namespace SmTypedOffset
open SmTypedAcross (Fits fits fits_iff)

def widths (count : Nat) :=
  fits .int8 count && fits .int16 count && fits .int32 count && fits .float64 count

theorem widths_iff {n} : widths n = true ↔ ∀ e, Fits e n := by
  rw [widths,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    fits_iff,fits_iff,fits_iff,fits_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ e
    have byBytes : ∀ x y : Element, x.bytes = y.bytes → Fits y n → Fits x n := by
      intro x y eq f
      apply fits_iff.mp
      rw [fits,eq]
      exact fits_iff.mpr f
    cases e <;> first | exact byBytes _ .int8 rfl a | exact byBytes _ .int16 rfl b |
      exact byBytes _ .int32 rfl c | exact byBytes _ .float64 rfl d
  · intro f;exact ⟨⟨⟨f _,f _⟩,f _⟩,f _⟩

end SmTypedOffset

namespace SmTypedDense
open Values (Datum)
open ByteConversions (atIndex)
open DataViews (zeros Span)
open TypedArrays.Species (big)
open SmTypedSeries (cell)
open TypedArrayResize (format)
open TypedArrayIndex (converted)

variable {n i : Nat}

def blank (n : Nat) := List.replicate n (cell 0)

theorem size (n : Nat) : (blank n).length = n := List.length_replicate

theorem found {x : Datum} (matchAt : atIndex (blank n) i = some x) : x = cell 0 := by
  unfold blank at matchAt
  induction n generalizing i with
  | zero => cases matchAt
  | succ n ih =>
    rw [List.replicate_succ] at matchAt
    cases i with
    | zero => cases matchAt;rfl
    | succ i => exact ih matchAt

structure Numeric (e : Element) : Prop where
  number : big e = false
  allowed : TypedArrayFamily.Family.numeric.contains e = true
  encode : (format e).encode (converted e (cell 0)) = some (0,false)
  decode : (format e).decode 0 = .primitive (cell 0)

theorem numeric (e : Element) (noBig : big e = false) : Numeric e := by
  cases e <;> first | cases noBig | skip
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem normal {e : Element} (ok : Numeric e) :
    TypedColumn.Normalized e (blank n) (blank n) := by
  have numeric : TypedArrayWrite.isBig e = false := by
    have valid := ok.number
    cases e <;> first | rfl | cases valid
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [blank,List.replicate_succ]
    exact .cons (.primitive (by rw [numeric]; rfl) ok.encode ok.decode) ih

theorem zero_read (a : Span) : a.read zeros = 0 :=
  DataViews.pack_zero (bytes:=zeros) (fun _ => rfl) _ _ _

end SmTypedDense
end JsProof.Test262
