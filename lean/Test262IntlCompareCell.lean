import Test262IntlCompareData
import Test262IntlLanguageTagsLoop

/-!
A helper condition on four collation weights is sufficient. Read each element once for the call and once again for building the diagnostic, with the previous conversion's heap in between. Produce the two boolean equality tests and their exact diagnostic suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Intl.Compare (Comparator run resolved)
open Intl.Options (ascii)
open ArrayCallback.Dense (base data)
open IntlLanguageTags (Size increment)

def StepReads (left : Bool) (h : Trace) (i : Nat) (x : Cell) (lit : Bool) :=
  (base noCall).get (scene left h) i (Assign.indexKey x.index) =
    some (.normal (x.value lit),scene left h)

theorem reads (left : Bool) (h : Trace) (x y : Cell) :
    StepReads left h 4 x left ∧ StepReads left h 5 y (!left) := by
  constructor
  · cases x <;> rfl
  · cases y <;> rfl

def Separates (cmp : Comparator) :=
  ∀ x y : Cell, (cmp x.key y.key).isZero = decide (x.key = y.key)

theorem distinguishes (x y : Cell) :
    decide (x.key = y.key) = decide (Number.ofNat x.index = Number.ofNat y.index) := by
  have low (c : Cell) : c.index ≤ 2^53 := by cases c <;> decide
  have first : decide (x.key = y.key) = decide (x.index = y.index) := by
    cases x <;> cases y <;> rfl
  rw [first]
  by_cases same : x.index = y.index
  · rw [decide_eq_true same,decide_eq_true (congrArg Number.ofNat same)]
  · have diff : Number.ofNat x.index ≠ Number.ofNat y.index :=
      fun eq => same (Number.natural_injective (low _) (low _) eq)
    rw [decide_eq_false same,decide_eq_false diff]

def explanation (x y : Cell) (eq : Bool) :=
  ascii "localeCompare treats " ++ x.key ++ ascii " and " ++ y.key ++ ascii " as " ++
    (if eq then ascii "equal" else ascii "different") ++ [46]

def partialLog (left : Bool) (x y : Cell) (h : Trace) :=
  concat left x (after left x y h)
def finish (left : Bool) (x y : Cell) (h : Trace) :=
  concat (!left) y (partialLog left x y h)

def Described (left : Bool) (h : Trace) (c : Cell) (lit : Bool) :=
  Conversion.Exotic.Converts ops.conversion ops.toPrimitive (scene left h) none
    (c.value lit) (.normal (primitive c lit),scene left (concat lit c h)) ∧
  codec.asText (primitive c lit) = some (.normal c.key)

structure Compared (left : Bool) (cmp : Comparator) (x y : Cell) (h t : Trace) : Prop where
  first : StepReads left h 4 x left
  second : StepReads left h 5 y (!left)
  call : run ops (scene left h) (x.value left) [y.value (!left)] (resolved cmp) =
    some (.normal (cmp x.key y.key),scene left (after left x y h))
  again : StepReads left (after left x y h) 4 x left
  lhs : Described left (after left x y h) x left
  next : StepReads left (partialLog left x y h) 5 y (!left)
  rhs : Described left (partialLog left x y h) y (!left)
  state : t = finish left x y h
  test : (cmp x.key y.key).isZero = decide (Number.ofNat x.index = Number.ofNat y.index)
  diagnostic : explanation x y (cmp x.key y.key).isZero =
    explanation x y (decide (x.index = y.index))

theorem compared (left : Bool) {cmp : Comparator} (sep : Separates cmp) (x y h) :
    Compared left cmp x y h (finish left x y h) := by
  refine ⟨(reads _ _ x y).1,(reads _ _ x y).2,pair ..,(reads _ _ x y).1,plus ..,
    (reads _ _ x y).2,plus ..,rfl,(sep x y).trans (distinguishes x y),?_⟩
  rw [sep]
  cases x <;> cases y <;> rfl

end JsProof.Test262.IntlCompare
