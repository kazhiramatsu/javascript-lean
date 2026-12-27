import RegExpPropertyRanges

/-!
regExpUtils.buildString appends the lone points followed by inclusive
runs, flushing each group in chunks. A grouping of that sequence into
any finite list of chunks yields exactly the same sequence of code units.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Property
open Values

abbrev Intervals := List (Nat × Nat)

def expand : Intervals → List Nat
  | [] => []
  | (i,j)::spans => consecutive i (j-i) (expand spans)

def size : Intervals → Nat
  | [] => 0
  | (i,j)::spans => (j-i+1) + size spans

def fits (a : Atom) : Nat → Intervals → Bool
  | _, [] => true
  | prev, (i,j)::spans =>
    decide (i ≤ j ∧ j < 0x110000) &&
    decide (j < 0xdc00 ∨ 0xdc00 ≤ i) &&
    decide (¬Text.SurrogatePair prev i) &&
    a.covers i j && fits a j spans

theorem expanded_size (spans : Intervals) : (expand spans).length = size spans := by
  induction spans with
  | nil => rfl
  | cons pair _ ih =>
    cases pair
    rw [expand, consecutive_length, ih, size]

theorem fits_sound {a : Atom} {spans : Intervals} {prev : Nat}
    (checked : fits a prev spans = true) : Packed a prev (expand spans) := by
  induction spans generalizing prev with
  | nil => exact .empty
  | cons pair spans ih =>
    obtain ⟨i,j⟩ := pair
    simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨le,small⟩,ok⟩,apart⟩,inRange⟩,tail⟩ := checked
    have hi : i + (j - i) = j := Nat.add_sub_of_le le
    apply consecutive_packed _ apart
    · rw [hi]
      exact fun _ l r => a.covered inRange small l r
    · rw [hi]; exact ih tail
    · rw [hi]; exact ok

structure Block where
  single : List Nat
  ranges : Intervals
  deriving Lean.ToExpr

def Block.spans (b : Block) : Intervals :=
  (b.single.map fun x => (x,x)) ++ b.ranges

def Block.points (b : Block) := expand b.spans

theorem Block.sequence (b : Block) : b.points = b.single ++ expand b.ranges := by
  obtain ⟨xs,rs⟩ := b
  unfold points spans
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, expand, Nat.sub_self, consecutive, ih]
    rfl

def pieces : List (List Nat) → Text
  | [] => []
  | part::parts => text part ++ pieces parts

theorem chunked (chunks : List (List Nat)) : pieces chunks = text chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons _ _ ih => rw [pieces, List.flatten_cons, text_append, ih]

def Block.ok (a : Atom) (b : Block) : Bool :=
  !b.spans.isEmpty && decide (size b.spans ≤ 0x110000) && fits a 0 b.spans

structure Succeeds (a : Atom) (b : Block) : Prop where
  shape : b.points = b.single ++ expand b.ranges
  capacity : Text.Representable (text b.points)
  whole : Matches a (text b.points)
  each : ∀ n ∈ b.points, a.accepts n
  chunks : ∀ parts : List (List Nat), parts.flatten = b.points → Matches a (pieces parts)

theorem Packed.each {prev : Nat} {a : Atom} {xs : List Nat} (h : Packed a prev xs) :
    ∀ n ∈ xs, a.accepts n := by
  induction h with
  | empty => intro n mem; cases mem
  | add _ current _ tail =>
    intro n mem
    cases mem with
    | head => exact current
    | tail _ m => exact tail n m

theorem passes {a : Atom} {b : Block} (ok : b.ok a = true) : Succeeds a b := by
  obtain ⟨pair,fit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨populated,count⟩ := Bool.and_eq_true_iff.mp pair
  have packed : Packed a 0 b.points := fits_sound fit
  have length : b.points.length ≤ 0x110000 := by
    rw [Block.points, expanded_size]
    exact of_decide_eq_true count
  have nonempty : b.points ≠ [] := by
    rw [Block.points]
    cases h : b.spans with
    | nil => rw [h] at populated; cases populated
    | cons p rest =>
      obtain ⟨i,j⟩ := p
      rw [expand]
      cases j-i <;> exact List.cons_ne_nil _ _
  have whole := packed.matches nonempty
  refine ⟨b.sequence,packed.capacity length,whole,packed.each,?_⟩
  intro parts equal
  rw [chunked,equal]
  exact whole

end JsProof.RegExp.Property
