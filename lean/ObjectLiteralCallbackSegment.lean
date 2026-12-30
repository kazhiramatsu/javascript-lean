import ObjectLiteralReplaceLimit
import ObjectStringReplaceTrace

/-! Exact endpoints for the strict replacer's substring calls.
At a hit the position, search length and their sum are all exactly
representable binary64 integers. We only need these additions. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)

inductive Piece where
  | before | found | after
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | constant (value : Text)
  | slice (piece : Piece) (twice : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def ExactSum (p n z : Number) : Prop :=
  ∃ u v, p.finiteUnits = some (false,u) ∧ n.finiteUnits = some (false,v) ∧
    z.finiteUnits = some (false,u+v)

variable {s q : Text} {i : Nat}

theorem endpoint (room : s.length ≤ ArraySearch.limit) (hit : At s q i) :
    ExactSum (.ofNat i) (.ofNat q.length) (.ofNat (i + q.length)) := by
  have sum := Nat.le_trans (Nat.le_trans hit.1 room) (show ArraySearch.limit ≤ 2^53 by decide)
  have pos := Nat.le_trans (Nat.le_add_right i q.length) sum
  have len := Nat.le_trans (Nat.le_add_left q.length i) sum
  refine ⟨_,_,Number.natural_exact pos,Number.natural_exact len,?_⟩
  rw [← Nat.add_mul]
  exact Number.natural_exact sum

def offset (n : Nat) := ArraySearch.truncate (.ofNat n)

def Piece.read (s q : Text) (i : Nat) : Piece → Text
  | .before => Segment.substring.answer s (offset 0) (some (offset i))
  | .found => Segment.substring.answer s (offset i) (some (offset (i+q.length)))
  | .after => Segment.substring.answer s (offset (i+q.length)) none

def Piece.value (s q : Text) (i : Nat) : Piece → Text
  | .before => s.take i
  | .found => q
  | .after => s.drop (i+q.length)

theorem window {a b : Nat} (room : s.length ≤ ArraySearch.limit)
    (ord : a ≤ b) (inRange : b ≤ s.length) :
    Segment.substring.answer s (offset a) (some (offset b)) = (s.drop a).take (b-a) := by
  have safe := Nat.le_trans (Nat.le_trans inRange room) (show ArraySearch.limit ≤ 2^53 by decide)
  simp only [Segment.answer,Segment.window,Segment.bound,offset,
    ArraySearch.trunc_nat safe,ArraySearch.trunc_nat (Nat.le_trans ord safe),
    ArrayEdit.clamp,Option.map_some,Option.getD_some,Span.read,Span.count,
    Nat.min_eq_right inRange,Nat.min_eq_right (Nat.le_trans ord inRange),
    Nat.min_eq_left ord,Nat.max_eq_right ord]

theorem trailing {a : Nat} (room : s.length ≤ ArraySearch.limit) (inRange : a ≤ s.length) :
    Segment.substring.answer s (offset a) none = s.drop a := by
  have safe := Nat.le_trans (Nat.le_trans inRange room) (show ArraySearch.limit ≤ 2^53 by decide)
  simp only [Segment.answer,Segment.window,Segment.bound,offset,ArraySearch.trunc_nat safe,
    ArrayEdit.clamp,Option.map_none,Option.getD_none,Span.read,Span.count,
    Nat.min_eq_right inRange,Nat.min_eq_left inRange,Nat.max_eq_right inRange]
  exact List.take_of_length_le (Nat.le_of_eq List.length_drop)

theorem piece_read (p : Piece) (room : s.length ≤ ArraySearch.limit) (hit : At s q i) :
    p.read s q i = p.value s q i := by
  cases p with
  | before =>
    rw [Piece.read,window room (Nat.zero_le _) (Occurrence.bounded hit),List.drop_zero,
      Nat.sub_zero,Piece.value]
  | found =>
    rw [Piece.read,window room (Nat.le_add_right ..) hit.1,Nat.add_sub_cancel_left,
      hit.2,Piece.value]
  | after => exact trailing room hit.1

end JsProof.Objects.LiteralCallback
