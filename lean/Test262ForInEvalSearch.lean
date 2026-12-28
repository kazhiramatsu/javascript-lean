import ObjectStringSearch
import NumberOrder

/-!
IndexOf with no position, followed by a strict inequality against
the integer minus one. Logical and bitwise conjunction have different
evaluation orders on a failing prefix. For these predicate operands
the integer conversions used by bitwise AND are exactly 0 and 1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text Datum Number)
open JsProof.Objects.Strings

/-- The omitted position converts to NaN, which clamps to zero. -/
def found (s q : Text) := (Occurrence.first s q 0).isSome

theorem found_iff {s q} : found s q = true ↔ ∃ i, Occurrence.At s q i := by
  rw [found,Occurrence.first_any (Nat.zero_le _)]
  exact ⟨fun ⟨i,_,atI⟩ => ⟨i,atI⟩,fun ⟨i,atI⟩ => ⟨i,Nat.zero_le _,atI⟩⟩

def minusOne := Datum.number (Number.ofInt (-1))

theorem index_ne (n : Nat) : Datum.number (Number.ofNat n) ≠ minusOne := by
  intro bad
  have eq := Datum.number.inj bad
  have positive := Number.natural_nonnegative n
  rw [eq] at positive
  exact Bool.noConfusion positive

theorem comparison {s q} :
    found s q = true ↔ Search.answer s q .nan .indexOf ≠ minusOne := by
  rw [found,Search.answer,Search.nan]
  cases Occurrence.first s q 0 with
  | none => exact ⟨(fun h => by cases h),fun ne => False.elim (ne rfl)⟩
  | some i => exact ⟨fun _ => index_ne i,fun _ => rfl⟩

inductive Join where
  | short | bitAnd
  deriving Lean.ToExpr, DecidableEq

def bit (ok : Bool) : Nat := if ok then 1 else 0

/-- The two 32-bit values have all high bits clear. The only
possibly set bit of their conjunction is the product of their low bits. -/
def both (a b : Bool) := decide (bit a * bit b ≠ 0)

theorem numeric (a b : Bool) : both a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Keep the ordered argument list that was actually reached. A failed
left conjunct short-circuits only the logical operator. -/
def series (mode : Join) (s : Text) : List Text → Bool × List Text
  | [] => (true,[])
  | q::qs =>
    let hit := found s q
    match mode with
    | .short =>
      if hit then
        let rest := series mode s qs
        (rest.1,q::rest.2)
      else (false,[q])
    | .bitAnd =>
      let rest := series mode s qs
      (both hit rest.1,q::rest.2)

theorem success {mode s qs} :
    (series mode s qs).1 = true ↔ ∀ q ∈ qs, ∃ i, Occurrence.At s q i := by
  induction qs with
  | nil => exact ⟨(fun _ _ h => by cases h),fun _ => rfl⟩
  | cons q qs ih =>
    have splitSeries : (series mode s (q::qs)).1 = (found s q && (series mode s qs).1) := by
      cases mode with
      | short => rw [series]; cases found s q <;> rfl
      | bitAnd => rw [series]; exact numeric _ _
    rw [splitSeries,Bool.and_eq_true,found_iff,ih]
    constructor
    · rintro ⟨first,more⟩ t mem
      cases mem with
      | head => exact first
      | tail _ h => exact more t h
    · intro every
      exact ⟨every _ (.head _),fun t h => every _ (.tail _ h)⟩

theorem all_calls {mode s qs} (ok : (series mode s qs).1 = true) :
    (series mode s qs).2 = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have first := found_iff.mpr ((success.mp ok) q (.head _))
    have tail := ih (success.mpr fun p mem => success.mp ok p (.tail _ mem))
    cases mode <;> rw [series] <;> dsimp only
    · rw [first]; exact congrArg (List.cons q) tail
    · exact congrArg (List.cons q) tail

end JsProof.Test262.ForInEval
