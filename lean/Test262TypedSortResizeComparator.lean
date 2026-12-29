import ObjectTypedNatSchedule
import Test262TypedSortResizeNumbers
import Test262TypedSortResizeSyntax

/-!
Comparison on typed elements. The default path uses CompareTypedArrayElements
keys. The custom path uses exact Number conversion, remainder and both
directions of the relational comparison. Reusing a pure remainder for the
second parity test cannot add any observable events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays.NatSort (Grade scalar sign)


def Order.grade : Order → Grade
  | .standard => fun n => n
  | .oddFirst => fun n => if n % 2 = 1 then (n : Int) else (11+n : Nat)

def choose (oddX oddY less more : Bool) : Int :=
  if oddX && !oddY then -1 else if !oddX && oddY then 1 else
  if less then -1 else if more then 1 else 0

def Order.cmp (how : Order) (big : Bool) (a b : V) : Option Int := do
  match how with
  | .oddFirst =>
    let x ← ForOf.Resize.observed a
    let y ← ForOf.Resize.observed b
    return choose (← odd x) (← odd y) (x.lt y) (y.lt x)
  | .standard =>
    let .numeric x ← TypedArrays.Order.key big a | none
    let .numeric y ← TypedArrays.Order.key big b | none
    return sign x y

private def each (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && each p n

private theorem each_ok {p n} (ok : each p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i lt;cases lt
  | succ n ih =>
    rw [each,Bool.and_eq_true] at ok
    intro i lt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
    | inl eq => exact eq.symm ▸ ok.1
    | inr lt => exact ih ok.2 i lt

private def aligned (x y : Nat) := decide (
  choose (decide (x%2 = 1)) (decide (y%2 = 1)) (decide (x < y)) (decide (y < x)) =
    sign (Order.oddFirst.grade x) (Order.oddFirst.grade y))

private theorem audit : each (fun x => each (aligned x) 11) 11 = true := by kernel_rfl

private theorem cast (big : Bool) (x : Nat) :
    ForOf.Resize.observed (scalar big x) = some (.ofNat x) :=
  IteratorResizeCallback.converted big x

private theorem finite {x : Nat} (h : x < 11) : x ≤ 2^53 :=
  Nat.le_trans (Nat.le_of_lt h) (by decide)

theorem custom {x y} (big : Bool) (hx : x < 11) (hy : y < 11) :
    Order.oddFirst.cmp big (scalar big x) (scalar big y) =
      some (sign (Order.oddFirst.grade x) (Order.oddFirst.grade y)) := by
  rw [Order.cmp,cast big x,cast big y]
  dsimp only [Option.bind,Bind.bind]
  rw [parity_at x hx,parity_at y hy]
  dsimp only [Option.bind,Bind.bind]
  rw [Number.natural_lt (finite hx) (finite hy),Number.natural_lt (finite hy) (finite hx)]
  exact congrArg some (of_decide_eq_true (each_ok (each_ok audit x hx) y hy))

private theorem ascending {x y} (hx : x < 11) (hy : y < 11) (lt : x < y) :
    TypedArrays.Order.ordinal (.ofNat x) < TypedArrays.Order.ordinal (.ofNat y) := by
  apply TypedArrays.Order.increasing
  rw [Number.natural_lt (finite hx) (finite hy)]
  exact decide_eq_true lt

theorem builtin {x y} (big : Bool) (hx : x < 11) (hy : y < 11) :
    Order.standard.cmp big (scalar big x) (scalar big y) =
      some (sign (Order.standard.grade x) (Order.standard.grade y)) := by
  cases big
  · change some (sign (TypedArrays.Order.ordinal (.ofNat x))
      (TypedArrays.Order.ordinal (.ofNat y))) = some (sign x y)
    unfold sign
    rcases Nat.lt_trichotomy x y with lt|rfl|gt
    · rw [ite_eq_left (ascending hx hy lt),ite_eq_left (Int.ofNat_lt.mpr lt)]
    · rw [ite_eq_right (Int.lt_irrefl _),ite_eq_right (Int.lt_irrefl _),
        ite_eq_right (Int.lt_irrefl _),ite_eq_right (Int.lt_irrefl _)]
    · have more := ascending hy hx gt
      have rev := Int.ofNat_lt.mpr gt
      rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt more)),ite_eq_left more,
        ite_eq_right (Int.not_lt.mpr (Int.le_of_lt rev)),ite_eq_left rev]
  · rfl

theorem sorted {xs : List Nat} (small : ∀ x ∈ xs, x < 11) (big : Bool) (how : Order) :
    TypedArrays.NatSort.Sorted big how.grade xs (TypedArrays.NatSort.sort how.grade xs) (how.cmp big) := by
  apply TypedArrays.NatSort.sorted
  · exact fun x h => Nat.le_trans (Nat.le_of_lt (small x h)) (by decide)
  · intro x hx y hy
    cases how
    · exact builtin big (small x hx) (small y hy)
    · exact custom big (small x hx) (small y hy)
end JsProof.Test262.TypedSortResize
