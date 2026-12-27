import ObjectStringSegment

/-! ECMAScript 2025 Annex B.2.2.1. The second operand is a count.
The final end index is bounded even for a very large count. The
window and all unit laws concern UTF-16, including lone surrogates. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Substr
open Values (Text)

def first (size : Nat) (i : Offset) := ArrayEdit.relative size i

def amount (size : Nat) : Option Offset → Nat
  | none => size
  | some x => ArrayEdit.clamp size x

def window (size : Nat) (i : Offset) (n : Option Offset) : Span :=
  let a := first size i
  ⟨a,min (a + amount size n) size⟩

def answer (s : Text) (i : Offset) (n : Option Offset) :=
  (window s.length i n).read s

theorem first_le (size : Nat) (i : Offset) : first size i ≤ size :=
  ArrayEdit.relative_le _ _

theorem amount_le (size : Nat) (n : Option Offset) : amount size n ≤ size := by
  cases n with
  | none => exact Nat.le_refl _
  | some => exact ArrayEdit.clamp_le _ _

theorem relative (size n : Nat) :
    first size (.negative n) = size - (n+1) ∧ first size .negInfinity = 0 ∧
    first size .posInfinity = size := by
  simp only [first,ArrayEdit.relative,ArraySearch.forward,
    Nat.min_eq_right (Nat.sub_le size (n+1)),Nat.min_eq_right (Nat.zero_le _),
    Nat.min_eq_right (Nat.le_refl _),and_self]

theorem valid (size : Nat) (i : Offset) (n : Option Offset) :
    (window size i n).Valid size := ⟨first_le _ _,Nat.min_le_right ..⟩

theorem forward (size : Nat) (i : Offset) (n : Option Offset) :
    (window size i n).first ≤ (window size i n).last :=
  Nat.le_min.mpr ⟨Nat.le_add_right _ _,first_le _ _⟩

theorem count (size : Nat) (i : Offset) (n : Option Offset) :
    (window size i n).count = min (amount size n) (size - first size i) := by
  dsimp only [window,Span.count]
  cases Nat.le_total (first size i + amount size n) size with
  | inl left =>
    have room := Nat.sub_le_sub_right left (first size i)
    rw [Nat.add_sub_cancel_left] at room
    rw [Nat.min_eq_left left,Nat.add_sub_cancel_left,Nat.min_eq_left room]
  | inr right =>
    have bound := Nat.sub_le_sub_right right (first size i)
    rw [Nat.add_sub_cancel_left] at bound
    rw [Nat.min_eq_right right,Nat.min_eq_right bound]

theorem length (s : Text) (i : Offset) (n : Option Offset) :
    (answer s i n).length = min (amount s.length n) (s.length - first s.length i) :=
  (Span.length (valid ..)).trans (count ..)

theorem units {s : Text} (within : j < (answer s i n).length) :
    ∃ inside : first s.length i + j < s.length,
      (answer s i n)[j] = s[first s.length i+j] := Span.units within

theorem representable (s : Text) (ok : Text.Representable s) (i : Offset) (n : Option Offset) :
    Text.Representable (answer s i n) := Span.representable (valid ..) ok

theorem missing (s : Text) (i : Offset) :
    answer s i none = Segment.slice.answer s i none := by
  dsimp only [answer,window,amount,Segment.answer,Segment.window,Segment.bound,
    first,Option.map_none,Option.getD_none]
  rw [Nat.min_eq_right (Nat.le_add_left _ _)]

theorem negative (s : Text) (i : Offset) (n : Nat) :
    answer s i (some (.negative n)) = [] :=
  Span.empty (Nat.min_le_left ..) _

theorem reference (s : Text) (i : Offset) (n : Option Offset) :
    let w := window s.length i n
    Segment.substring.answer s (.natural w.first) (some (.natural w.last)) = answer s i n := by
  let w := window s.length i n
  have order : w.first ≤ w.last := forward ..
  have bound : w.Valid s.length := valid ..
  change Segment.substring.answer s (.natural w.first) (some (.natural w.last)) = w.read s
  simp only [Segment.answer,Segment.window,Segment.bound,ArrayEdit.clamp,Option.map_some,
    Option.getD_some,Nat.min_eq_right bound.1,Nat.min_eq_right bound.2,
    Nat.min_eq_left order,Nat.max_eq_right order]

end JsProof.Objects.Strings.Substr
