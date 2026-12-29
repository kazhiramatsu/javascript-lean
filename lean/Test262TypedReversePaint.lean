import Test262TypedReverseRegion

/-!
Explicit element initializers, helper observations and byte-level readback
for a dense prefix extended through a second alias.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

abbrev Valid (s : History) := ∀ u ∈ s, u.Valid
def row (xs : Column) : Row := fun i => (atIndex xs i).getD .undef

inductive Assignments (w : Witness) (le : Bool) : Nat → Column → History → History → Prop where
  | nil : Assignments w le i [] s s
  | next : TypedSwaps.Sets w le s i x r → Assignments w le (i+1) xs r t →
      Assignments w le i (x::xs) s t

variable {w : Witness} {le : Bool} {s t : History} {n i : Nat} {xs : Column}

theorem assigned (size : w.length = some n) (names : TypedSwaps.Named n)
    (fit : i + xs.length ≤ n) (sets : Writes w le i xs xs s t) :
    Assignments w le i xs s t := by
  induction xs generalizing s i with
  | nil => cases sets;exact .nil
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at fit
    have inside : i < n := Nat.le_trans (Nat.le_add_right _ xs.length) fit
    cases sets with
    | cons conv encode decode tail =>
      exact .next (TypedSwaps.reflects size (names i inside) inside (.cons conv encode decode .nil))
        (ih fit tail)

theorem initialized (known : Valid s) (length : xs.length = n) (sets : Writes w le 0 xs xs s t) :
    Cells w le n (row xs) t := by
  subst n
  refine ⟨sets.valid known,?_,?_⟩
  · intro i hi
    obtain ⟨x,here⟩ := TypedArrayIndex.in_range.mpr hi
    obtain ⟨y,other,ok⟩ := sets.normalized.nth here
    rw [here] at other
    cases other
    rw [row,here]
    exact TypedColumn.lane_iff.mpr ok
  · intro pick allowed i hi
    obtain ⟨x,here⟩ := TypedArrayIndex.in_range.mpr hi
    have read := sets.read allowed here
    rw [Nat.zero_add] at read
    rw [row,here]
    exact read

theorem extended {a : Row} {x : Datum} (seen : Cells w le n a s)
    (exact : TypedSwaps.stable w x) (push : Writes w le n [x] [x] s t) :
    Cells w le (n+1) (TypedSwaps.set a n x) t := by
  have part := seen.store exact push
  refine ⟨part.valid,?_,?_⟩
  · intro j hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · subst j;rw [TypedSwaps.set,ite_eq_left rfl];exact exact
    · exact part.stable _ lt
  · intro pick allowed j hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · subst j;rw [TypedSwaps.set,ite_eq_left rfl];exact push.read allowed (j:=0) rfl
    · exact part.read pick allowed j lt

def matchesFrom (a : Row) : Nat → Column → Bool
  | _,[] => true
  | i,x::xs => decide (a i = x) && matchesFrom a (i+1) xs

theorem matchesCell {a : Row} (ok : matchesFrom a i xs = true)
    {j : Nat} {x : Datum} (hit : atIndex xs j = some x) : a (i+j) = x := by
  induction xs generalizing i j with
  | nil => cases j <;> cases hit
  | cons x xs ih =>
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => cases hit;exact of_decide_eq_true h
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih r hit

structure Compared (w : Witness) (le : Bool) (s : History) (xs : Column) : Prop where
  length : w.length = some xs.length
  each : ∀ i x, atIndex xs i = some x → TypedSwaps.Gets w le s i x

theorem compared {a : Row} {limit : Nat} (size : w.length = some n)
    (names : TypedSwaps.Named n) (bounds : n ≤ limit)
    (cells : Cells w le limit a s) (length : xs.length = n)
    (matchAll : matchesFrom a 0 xs = true) : Compared w le s xs := by
  subst n
  refine ⟨size,?_⟩
  intro i x hit
  have inside := TypedArrayIndex.in_range.mp ⟨x,hit⟩
  have value := matchesCell matchAll hit
  rw [Nat.zero_add] at value
  rw [← value]
  exact cells.gets bounds size (names _ inside) inside
end JsProof.Test262.TypedReverse
