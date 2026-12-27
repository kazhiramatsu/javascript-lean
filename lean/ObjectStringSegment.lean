import ObjectStringIndex

/-! ECMA-262 (2025) §§22.1.3.22 and 22.1.3.25. slice uses relative
indices and returns an empty string on reversal. substring clamps
before sorting the two boundaries. Neither operation can join a pair of
nonadjacent code units or change the content of an isolated surrogate. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Text)

inductive Segment where
  | slice | substring
  deriving Repr, Lean.ToExpr, DecidableEq

structure Span where
  first : Nat
  last : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def Span.count (w : Span) := w.last - w.first
def Span.read (w : Span) (s : Text) : Text := (s.drop w.first).take w.count
def Span.Valid (w : Span) (n : Nat) : Prop := w.first ≤ n ∧ w.last ≤ n

def Segment.bound : Segment → Nat → Offset → Nat
  | .slice => ArrayEdit.relative
  | .substring => ArrayEdit.clamp

def Segment.window (m : Segment) (len : Nat) (a : Offset) (b : Option Offset) : Span :=
  let left := m.bound len a
  let right := (b.map (m.bound len)).getD len
  match m with
  | .slice => ⟨left,right⟩
  | .substring => ⟨min left right,max left right⟩

def Segment.answer (m : Segment) (s : Text) (a : Offset) (b : Option Offset) : Text :=
  (m.window s.length a b).read s

variable {s : Text} {w : Span} {i : Nat}

theorem Span.length (ok : w.Valid s.length) : (w.read s).length = w.count := by
  rw [read,List.length_take,List.length_drop,Nat.min_eq_left]
  exact Nat.sub_le_sub_right ok.2 _

theorem Span.units (within : i < (w.read s).length) :
    ∃ inside : w.first + i < s.length, (w.read s)[i] = s[w.first+i] := by
  have lt : i < s.length - w.first := by
    rw [read,List.length_take,List.length_drop] at within
    exact Nat.lt_of_lt_of_le within (Nat.min_le_right ..)
  have inside := Nat.add_lt_of_lt_sub lt
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm];exact inside
  · simp only [read,List.getElem_take,List.getElem_drop]

theorem Span.representable (ok : w.Valid s.length) (valid : Text.Representable s) :
    Text.Representable (w.read s) := by
  refine ⟨?_,?_⟩
  · intro u hu
    exact valid.1 _ (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  · rw [Span.length ok]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans ok.2 valid.2)

theorem Span.empty (h : w.last ≤ w.first) (s : Text) : w.read s = [] := by
  rw [read,count,Nat.sub_eq_zero_of_le h,List.take_zero]

theorem Segment.bound_le (m : Segment) (n : Nat) (x : Offset) : m.bound n x ≤ n := by
  cases m
  · exact ArrayEdit.relative_le _ _
  · exact ArrayEdit.clamp_le _ _

theorem Segment.valid (m : Segment) (len : Nat) (a : Offset) (b : Option Offset) :
    (m.window len a b).Valid len := by
  have left := m.bound_le len a
  have right : (b.map (m.bound len)).getD len ≤ len := by
    cases b with
    | none => exact Nat.le_refl _
    | some x => exact m.bound_le len x
  cases m with
  | slice => exact ⟨left,right⟩
  | substring => exact ⟨Nat.le_trans (Nat.min_le_left ..) left,Nat.max_le.mpr ⟨left,right⟩⟩

theorem Segment.representable (m : Segment) (valid : Text.Representable s)
    (a : Offset) (b : Option Offset) : Text.Representable (m.answer s a b) :=
  Span.representable (m.valid _ _ _) valid

theorem slice_reversed (s : Text) (a b : Offset)
    (back : ArrayEdit.relative s.length b ≤ ArrayEdit.relative s.length a) :
    Segment.slice.answer s a (some b) = [] := Span.empty back s

theorem substring_swaps (s : Text) (a b : Offset) :
    Segment.substring.answer s a (some b) = Segment.substring.answer s b (some a) := by
  simp only [Segment.answer,Segment.window,Option.map_some,Option.getD_some]
  rw [Nat.min_comm,Nat.max_comm]

theorem same_positive (s : Text) (i j : Nat) (forward : i ≤ j) :
    Segment.slice.answer s (.natural i) (some (.natural j)) =
    Segment.substring.answer s (.natural i) (some (.natural j)) := by
  have order : min s.length i ≤ min s.length j := Nat.le_min.mpr
    ⟨Nat.min_le_left _ _,Nat.le_trans (Nat.min_le_right _ _) forward⟩
  simp only [Segment.answer,Segment.window,Segment.bound,ArrayEdit.relative,
    ArraySearch.forward,ArrayEdit.clamp,Option.map_some,Option.getD_some]
  rw [Nat.min_eq_left order,Nat.max_eq_right order]

theorem negative_start (s : Text) (i : Nat) :
    Segment.slice.answer s (.negative i) none = s.drop (s.length-(i+1)) ∧
    Segment.substring.answer s (.negative i) none = s := by
  simp only [Segment.answer,Segment.window,Segment.bound,ArrayEdit.negative,ArrayEdit.clamp,
    Option.map_none,Option.getD_none,Span.read,Span.count,Nat.zero_min,Nat.zero_max,
    Nat.sub_zero,List.drop_zero,List.take_length,and_true]
  rw [← List.length_drop,List.take_length]

end JsProof.Objects.Strings
