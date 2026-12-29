import Test262TypedRABResultSyntax

/-!
Typed result storage. The source may hold 10 after regrowth, so the
incrementing map needs 11. Check that each scalar survives conversion,
encoding and reading from its own offset in the fresh result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)

def eligible (big : Bool) (x : Datum) : Nat → Bool
  | 0 => false
  | n+1 => decide (x = value big n) || eligible big x n

def cell (big : Bool) (x : Datum) := eligible big x 12

theorem eligible_value {big : Bool} {x : Datum} {n : Nat}
    (yes : eligible big x n = true) : ∃ i, i < n ∧ x = value big i := by
  induction n with
  | zero => cases yes
  | succ n ih =>
    rw [eligible,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases yes with eq|prior
    · exact ⟨n,Nat.lt_succ_self _,eq⟩
    obtain ⟨i,lt,eq⟩ := ih prior
    exact ⟨i,Nat.lt_succ_of_lt lt,eq⟩

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1200000 in
theorem eleven (e : Element) : exactCell e (value (format e).big 11) = true := by
  cases e <;> kernel_rfl

theorem fits (e : Element) {x : Datum} (yes : cell (format e).big x = true) :
    TypedArrayWrite.scalar (format e).big x = some (.normal x) ∧ exactCell e x = true := by
  obtain ⟨i,small,eq⟩ := eligible_value yes
  subst x
  constructor
  · cases (format e).big <;> rfl
  · by_cases lt : i < 11
    · exact TypedRABCallback.codec e lt
    · have eq : i = 11 := Nat.le_antisymm (Nat.le_of_lt_succ small) (Nat.le_of_not_lt lt)
      rw [eq]
      exact eleven e

def Convertible (big : Bool) (xs : List Datum) :=
  ∀ x ∈ xs, TypedArrayWrite.scalar big x = some (.normal x)

theorem convertible {e : Element} {xs : List Datum}
    (yes : xs.all (cell (format e).big) = true) :
    Convertible (format e).big xs ∧ xs.all (exactCell e) = true := by
  rw [Values.checked_all] at yes
  refine ⟨fun x mem => (fits e (yes x mem)).1,?_⟩
  rw [Values.checked_all]
  exact fun x mem => (fits e (yes x mem)).2

theorem stored {e : Element} {xs : List Datum} (le : Bool)
    (yes : xs.all (cell (format e).big) = true) :
    Convertible (format e).big xs ∧ Stored e le xs.length xs := by
  obtain ⟨scalars,proof⟩ := convertible yes
  obtain ⟨last,wrote⟩ := TypedArrayIndex.fill (w:=fresh e xs.length) proof le 0 zeros
  refine ⟨scalars,rfl,last,wrote,?_⟩
  intro i x hit
  have actual := wrote.read hit
  rw [Nat.zero_add] at actual
  exact actual
end JsProof.Test262.TypedRABResult
