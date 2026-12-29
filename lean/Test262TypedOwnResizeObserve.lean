import Test262TypedOwnResizeRead

/-!
Reflect.has uses the integer-indexed exotic path even on an invalid
view. Reflect.ownKeys takes a fresh length and creates an ordinary
result array. Observations are invariant under arbitrary prototype
contents, byte values and endianness for the given numeric keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

theorem membership {S : Type} (a : Snapshot) (h : Heap S) (fuel : Nat) {i : Nat}
    (small : i < 10) : TypedArrayIndex.has a h (Assign.indexKey i) fuel =
      some (decide (i < a.record.length.getD 0)) := by
  have key := TypedSearch.key_proof small
  by_cases live : i < a.record.length.getD 0
  · rw [decide_eq_true live]
    cases measured : a.record.length with
    | none =>
      rw [measured] at live
      exact False.elim (Nat.not_lt_zero _ live)
    | some n =>
      rw [measured] at live
      have good := key.valid a.record n measured live
      exact (TypedArrayIndex.present (a:=a) key.canonical good h fuel).2.1
  · rw [decide_eq_false live]
    exact (TypedArrayIndex.missing (a:=a) key.canonical
      (TypedJoinGrowth.absent (a:=a) small live) h fuel).2.1

open Projection (Joined hasKeys output)
open TypedArrays.Keys (Created created Plan)

def Checks (w : Witness) (s : Text) :=
  (∀ (S : Type) (h : Heap S) (le : Bool) (bytes : DataViews.Bytes) (fuel i : Nat), i < 5 →
    TypedArrayIndex.has ⟨w,le,bytes⟩ h (Assign.indexKey i) fuel =
      some (decide (i < w.length.getD 0))) ∧ Joined (hasKeys (w.length.getD 0)) s

def Listed (w : Witness) (s : Text) :=
  ∀ proto, let p := plan w {prototype := proto}
           Created p 1 ∧ Projection.array (p.expand.map TypedArrays.Keys.value) = p.object 1 ∧
           Joined (p.expand.map TypedArrays.Keys.value) s

def Observed (has : Bool) (w : Witness) (s : Text) :=
  if has then Checks w s else Listed w s

theorem observed {has : Bool} {w : Witness} (small : w.length.getD 0 ≤ 5) :
    Observed has w (output has (w.length.getD 0)) := by
  cases has with
  | true =>
    exact ⟨fun _ h _ _ f i ok => membership _ h f (Nat.lt_of_lt_of_le ok (by decide)),
      Projection.joins true small⟩
  | false =>
    intro proto p
    refine ⟨created ?_ _,?_,Projection.joins false small⟩
    · change (emit 0 (w.length.getD 0) []).length ≤ _
      rw [TypedArrays.Keys.extent,List.length_nil,Nat.add_zero]
      exact Nat.le_trans small (by decide)
    · change Projection.array ((emit 0 (w.length.getD 0) []).map TypedArrays.Keys.value) =
        (Plan.mk (w.length.getD 0) []).object 1
      refine Projection.finite (P:=fun i => Projection.array ((emit 0 i []).map
        TypedArrays.Keys.value) = (Plan.mk i []).object 1) rfl rfl rfl rfl rfl rfl small

def region (fixed : Bool) : Region := ⟨1,if fixed then some 2 else none⟩

def live (fixed : Bool) (n : Nat) := ((region fixed).length n).getD 0

theorem bounded {fixed : Bool} {n : Nat} (small : n ≤ 5) :
    live fixed n ≤ 5 := by
  unfold live
  cases eq : (region fixed).length n with
  | none => exact Nat.zero_le _
  | some k => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (IteratorResize.room eq) small)

def check (has fixed : Bool) (n : Nat) (s : Text) :=
  decide (s = output has (live fixed n))

theorem checked {has fixed : Bool} {n : Nat} {s : Text} {b : Block} {e : Element}
    (small : n ≤ 5) (size : b.size = n*e.bytes) (ok : check has fixed n s = true) :
    Observed has ((region fixed).record e b) s := by
  have eq : ((region fixed).record e b).length.getD 0 = live fixed n :=
    congrArg (fun x : Option Nat => x.getD 0) (TypedJoinGrowth.measurable _ size)
  have seen := observed (has:=has) (w:=(region fixed).record e b)
    (show _ ≤ 5 by rw [eq];exact bounded small)
  rw [eq] at seen
  rw [of_decide_eq_true ok]
  exact seen
end JsProof.Test262.TypedOwnResize
