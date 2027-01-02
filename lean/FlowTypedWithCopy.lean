import FlowTypedSameStorage
import FlowLinearAsk

/-! Use the already converted replacement exactly at its own position.
All other positions are read from the current snapshot and written to
the new store in ascending order, including inaccessible source cells. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithComposition
open TypedWith
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open ByteConversions (Column)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.Linear (Code effect ask ask_iff)
open Flow (Runs)
variable {a : Snapshot} {w : Witness} {i k n : Nat} {le : Bool} {v x y : Datum} {ys : Column}
  {s t : Objects.DataViews.History}
open TypedSpeciesDefault (fresh)
open TypedColumnPlans (lane writes writes_iff)

def takeAt (a : Snapshot) (k : Nat) (v : Datum) (i : Nat) : Code Unit Datum :=
  if i = k then .done v else TypedStorage.probe a i

theorem take_iff : Trace (takeAt a k v i) () x () ↔ Take a k v i x := by
  constructor
  · intro ran
    by_cases hk : i = k
    · rw [takeAt,ite_eq_left hk,Trace,Flow.VM.execution_iff] at ran
      cases ran
      exact .replacement hk
    · rw [takeAt,ite_eq_right hk] at ran
      exact .original hk (TypedStorage.probe_iff.mp ran)
  · intro read
    cases read with
    | replacement eq => rw [takeAt,ite_eq_left eq]; exact .refl
    | original ne read => rw [takeAt,ite_eq_right ne]; exact TypedStorage.probe_iff.mpr read

theorem one_iff :
    Trace (lane w le i x) s y t ↔ TypedColumn.Writes w le i [x] [y] s t := by
  rw [← writes_iff,TypedColumnPlans.step]
  constructor
  · exact fun ran => ⟨y,t,[],ran,.refl,rfl⟩
  · rintro ⟨_,mid,_,ran,tail,eq⟩
    cases eq
    obtain ⟨_,rfl⟩ := TypedColumnPlans.zero.mp tail
    exact ran

def copy (a : Snapshot) (w : Witness) (le : Bool) (k : Nat) (v : Datum) :
    Nat → Nat → Code Objects.DataViews.History Column
  | _,0 => .done []
  | i,n+1 => ask (takeAt a k v i) fun x =>
    (lane w le i x).bind fun y =>
      (copy a w le k v (i+1) n).bind fun rest => .done (y::rest)

theorem copy_iff : Trace (copy a w le k v i n) s ys t ↔ Loop a w le k v i n ys s t := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction n generalizing s i ys with
    | zero => intro done; cases done; exact .stop
    | succ n ih =>
      rw [copy,ask_iff]
      rintro ⟨x,taken,more⟩
      obtain ⟨y,mid,written,tail⟩ := Runs.bind_iff.mp more
      obtain ⟨rest,post,later,finish⟩ := Runs.bind_iff.mp tail
      cases finish
      exact .next (take_iff.mp taken) (one_iff.mp (Flow.VM.execution_iff.mpr written)) (ih later)
  · intro run
    induction run with
    | stop => exact .done
    | next taken written _ ih =>
      rw [copy,ask_iff]
      exact ⟨_,take_iff.mpr taken,Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp (one_iff.mpr written),Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩⟩

def Produced (a : Snapshot) (n k : Nat) (v : Datum) (ys : Column) :=
  TypedSameType.Independent a.record n ∧
    ∃ raw log, TypedStorage.Copied a.record.view.element n a.little raw ys log ∧
      Trace (copy a (fresh a.record.view.element n) a.little k v 0 n) [] ys log

theorem produced_iff : Produced a n k v ys ↔ Copied a n k v ys := by
  constructor
  · rintro ⟨independent,raw,log,bytes,steps⟩
    exact ⟨independent,raw,log,TypedStorage.copied_iff.mp bytes,copy_iff.mp steps⟩
  · rintro ⟨independent,raw,log,bytes,steps⟩
    exact ⟨independent,raw,log,TypedStorage.copied_iff.mpr bytes,copy_iff.mpr steps⟩

end JsProof.Test262.TypedWithComposition
