import Test262TemporalMonthSetup

/-!
Expected values are obtained from the retained ordinary descriptors or
the selected arm of the nested conditional. Subtraction at this scale
is exact, including the positive zero index of the first element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Values (Number)
open ArrayCallback (indexValue)
open Assign (indexKey)
open TemporalYear (Table)
open CalendarMonth (width)
variable {S : Type} {w : World S} {r : Realm} {p : Program}
  {row : Row} {id : Option ObjectId} {m n : Nat}

theorem slot (xs : List Nat) (k : Nat) :
    Arrays.slot ((xs.map indexValue).map some) k = (width xs k).map indexValue := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => cases k with
    | zero => rfl
    | succ k => exact ih k

def ReadCell (w : World S) (i k n : Nat) :=
  ∀ call, Get call w.heap i (indexKey k) (.object i) 1 (.normal (indexValue n),w.heap)

theorem read_cell {i k} (h : Table w r.arrayProto i row.cells)
    (fits : row.fits) (idx : k < Arrays.maxLength) (ok : width row.cells k = some n) :
    ReadCell w i k n := by
  have size : ((row.cells.map indexValue).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,List.length_map];exact fits.2
  have atKey := Arrays.build_slot (some r.arrayProto) (row.cells.map indexValue).length size idx
  rw [slot,ok] at atKey
  exact fun _ => ⟨_,Search.own h atKey,.data⟩

def equals (a b : Nat) := (Number.ofNat a).strictEqual (Number.ofNat b)

theorem equals_iff {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    equals a b = true ↔ a = b := by
  have h := Number.strict_int_iff (a:=.ofNat a) (b:=.ofNat b) ha hb
  exact Iff.trans h (show Int.ofNat a = Int.ofNat b ↔ a = b from
    ⟨Int.ofNat.inj,congrArg Int.ofNat⟩)

def Difference (m : Nat) :=
  ∃ x y, (Number.ofNat m).finiteUnits = some (false,x+y) ∧
    (Number.ofNat 1).finiteUnits = some (false,y) ∧
    (Number.ofNat (m-1)).finiteUnits = some (false,x)

theorem subtract (lo : 1 ≤ m) (hi : m ≤ 2^53) : Difference m := by
  have e : m-1+1 = m := Nat.sub_add_cancel lo
  obtain ⟨x,y,a,b,c⟩ := CountedLoop.exact_increment (n:=m-1) (by rw [e];exact hi)
  rw [e] at c
  exact ⟨x,y,c,b,a⟩

-- Only numbers are compared at the second branch. The same-type
-- case of IsLooselyEqual dispatches to IsStrictlyEqual.
def choice (m y d common leap other first : Nat) :=
  if equals m d then (if equals y first then leap else other) else common

inductive Evaluated (p : Program) (row : Row) (w : World S) (m n : Nat) :
    Option ObjectId → Prop where
  | simple {j} : p.source = .entries → Difference m → ReadCell w j (m-1) n →
      Evaluated p row w m n (some j)
  | computed {i j} : p.source = .computed →
      (∀ call, Get call w.heap i (indexKey row.year) (.object i) 1 (.normal (.object j),w.heap)) →
      Difference m → ReadCell w j (m-1) n → Evaluated p row w m n (some j)
  | selected {d a b c} : p.source = .condition d a b c →
      choice m row.year d a b c p.a.year = n → Evaluated p row w m n none

theorem evaluate (ok : Bounds p) (fits : row.fits) (bound : Bound r p row w id)
    (lo : 1 ≤ m) (hi : m < 14) (expected : p.expected row m = some n) :
    Evaluated p row w m n id := by
  have idx : m - 1 < Arrays.maxLength :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le m 1) hi) (by decide)
  have small := Nat.le_trans (Nat.le_of_lt hi) (by decide : 14 ≤ 2^53)
  cases bound with
  | entry src arr =>
    rw [Program.expected,src] at expected
    exact .simple src (subtract lo small) (read_cell arr fits idx expected)
  | computed src obj key arr =>
    rw [Program.expected,src] at expected
    exact .computed src (fun _ => ⟨_,.own obj key,.data⟩)
      (subtract lo small) (read_cell arr fits idx expected)
  | @choice d a b c src =>
    have sh := ok.1
    rw [Shape,src] at sh
    have top : Arrays.maxLength ≤ 2^53 := by decide
    have y := Nat.le_trans (Nat.le_of_lt fits.1) top
    have z := Nat.le_trans (Nat.le_of_lt ok.2.2.1.1.1) top
    rw [Program.expected,src] at expected
    apply Evaluated.selected src
    apply Option.some.inj
    rw [← expected]
    simp only [choice,equals_iff small sh.2.1,equals_iff y z]
    by_cases e : m = d
    · rw [ite_eq_left e,ite_eq_right (fun ne : m ≠ d => ne e)]
    · rw [ite_eq_right e,ite_eq_left e]

end JsProof.Test262.TemporalMonth
