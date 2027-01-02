import FlowTypedWithCopy
import FlowClassSortOrder
import Test262TypedChange

/-! toReversed interleaves reads and writes. toSorted collects all
elements before the stable key order is computed. The key schedule
retains the source index of every equal element. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeComposition
open TypedChange
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open TypedArrayStates (Layout target)
open Objects.TypedArrays (Element Witness)
open ByteConversions (Column)
open Values (Datum)
open Flow.Linear (Code effect ask ask_iff)
open DataViewFlow (Trace)
variable {r : TypedChange.Row} {op : TypedChange.Action} {a : Snapshot}
  {n i : Nat} {l : Layout} {w : Witness} {e : Element} {f : Factory} {le : Bool}
  {xs ys : Column} {h t : Objects.DataViews.History}
open TypedStorage (probe probe_iff)
open TypedWithComposition (one_iff)
open TypedColumnPlans (lane)
open Flow (Runs)

def reverse (a : Snapshot) (w : Witness) :
    Nat → Nat → Code Objects.DataViews.History Column
  | _,0 => .done []
  | i,n+1 => ask (probe a n) fun x =>
    (lane w a.little i x).bind fun y =>
      (reverse a w (i+1) n).bind fun rest => .done (y::rest)

theorem reverse_iff :
    Trace (reverse a w i n) h ys t ↔ TypedChange.Reversed a w i n ys h t := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction n generalizing h i ys with
    | zero => intro done; cases done; exact .done
    | succ n ih =>
      rw [reverse,ask_iff]
      rintro ⟨x,taken,more⟩
      obtain ⟨y,mid,written,tail⟩ := Runs.bind_iff.mp more
      obtain ⟨rest,post,later,finish⟩ := Runs.bind_iff.mp tail
      cases finish
      exact .next (probe_iff.mp taken) (one_iff.mp (Flow.VM.execution_iff.mpr written)) (ih later)
  · intro run
    induction run with
    | done => exact .done
    | next taken written _ ih =>
      rw [reverse,ask_iff]
      exact ⟨_,probe_iff.mpr taken,Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp (one_iff.mpr written),Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩⟩

def collect (a : Snapshot) : Nat → Nat → Code Unit Column
  | _,0 => .done []
  | i,n+1 => (probe a i).bind fun head =>
    (collect a (i+1) n).bind fun tail => .done (head::tail)

theorem collect_iff : Trace (collect a i xs.length) () xs () ↔ Gathered a i xs := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing i with
    | nil => exact fun _ => .done
    | cons x xs ih =>
      rw [List.length_cons,collect,Runs.bind_iff]
      rintro ⟨head,⟨⟩,first,rest⟩
      obtain ⟨tail,⟨⟩,later,finish⟩ := Runs.bind_iff.mp rest
      cases finish
      exact .next (probe_iff.mp (Flow.VM.execution_iff.mpr first)) (ih later)
  · intro run
    induction run with
    | done => exact .done
    | next seen _ ih =>
      rw [List.length_cons,collect,Runs.bind_iff]
      exact ⟨_,_,Flow.VM.execution_iff.mp (probe_iff.mpr seen),Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩

def Ordered (key : Objects.ArraySort.Keyer) (xs ys : Column) :=
  Trace (Flow.SortSchedule.arrange key (xs.map Objects.Value.primitive)) ()
    (ys.map Objects.Value.primitive) ()

theorem ordered_iff {key : Objects.ArraySort.Keyer} :
    Ordered key xs ys ↔ Objects.TypedArrays.Order.InOrder key xs ys :=
  Flow.SortSchedule.stable.trans (and_iff_left rfl)

end JsProof.Test262.TypedChangeComposition
