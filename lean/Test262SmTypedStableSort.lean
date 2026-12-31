import Test262SmTypedStableSeries
import ObjectTypedNatSchedule
import Test262HarnessSelfValue

/-!
Combine typed stores, sort invocation and the entire output writeback on the original witness. The comparator theorem ranges over every permitted implementation schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeries
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)

open TypedArrays.NatSort (Sorted Grade datum)
open TypedSort (Opens)
open TypedArraySetup (Request)

def view (e : Element) (n : Nat) := (config e n).record (live e n)
def cell := datum false
abbrev Callback := V → V → Option Int

structure Positioned (w : Witness) (le : Bool) (contents : Column) (s t : History) : Prop where
  writes : Writes w le 0 contents contents s t
  assigned : Applied w le 0 contents s t
  state : Data w le contents t
  existsEncoding : Admits Update.word t

theorem position {w : Witness} {le : Bool} {xs : Column} {s : History}
    (fit : w.length = some xs.length) (small : xs.length ≤ 2^53)
    (normalized : Normalized w.view.element xs xs) (before : ∀ x ∈ s, x.Valid) :
    ∃ t, Positioned w le xs s t := by
  obtain ⟨t,all⟩ := normalized.written (w:=w) le 0 s
  have values := data fit small before all
  exact ⟨t,all,applied fit small all (by rw [Nat.zero_add];exact Nat.le_refl _),values,
    DataViews.canonical values.valid⟩

structure Sorts (e : Element) (n : Nat) (le : Bool) (g : Grade) (cmp : Callback)
    (xs ys : List Nat) (s t : History) : Prop where
  allocated : SmTypedSet.Built e n
  count : xs.length = n
  source : Positioned (view e n) le (xs.map cell) [] s
  invoked : Opens .zero (config e n) (bytesOf e n)
  ordered : Sorted false g xs ys cmp
  returned : Positioned (view e n) le (ys.map cell) s t

variable {e : Element} {n : Nat} {xs ys : List Nat} {g : Grade} {cmp : Callback}

theorem sorted (size : xs.length = n) (short : n ≤ 4096)
    (first : Normalized e (xs.map cell) (xs.map cell))
    (order : Sorted false g xs ys cmp)
    (last : Normalized e (ys.map cell) (ys.map cell)) (le : Bool) :
    ∃ s t, Sorts e n le g cmp xs ys s t := by
  have small := Nat.le_trans short (by decide : 4096 ≤ 2^53)
  have alloc := SmTypedSet.built e short
  have ok : (Request.direct n).ok e = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true short,rfl⟩
  have xlen : (xs.map cell).length = n := by rw [List.length_map,size]
  have ylen : (ys.map cell).length = n := by rw [List.length_map,order.same.length_eq,size]
  obtain ⟨s,source⟩ := position (w:=view e n) (s:=[]) (xs:=xs.map cell) (le:=le)
    (by rw [xlen]; exact alloc.available) (by rw [xlen];exact small) first (fun _ h => by cases h)
  obtain ⟨t,out⟩ := position (w:=view e n) (xs:=ys.map cell) (le:=le)
    (by rw [ylen];exact alloc.available) (by rw [ylen];exact small) last source.state.valid
  exact ⟨s,t,alloc,size,source,TypedSort.opens _ (TypedArraySetup.in_bounds ok .passthrough),order,out⟩

theorem Sorts.observed {s t le pick i d} (ok : Sorts e n le g cmp xs ys s t)
    (admit : Admits pick t) (atI : atIndex (ys.map cell) i = some d) :
    let a := Snapshot.mk (view e n) le (DataViews.replay pick t)
    a.descriptor (.ofNat i) = some (.fresh (.primitive d)) ∧
    Harness.same d d = true :=
  ⟨(ok.returned.state.read _ admit _ _ atI).2.2,(Harness.same_iff ..).mpr rfl⟩

end JsProof.Test262.SmTypedSeries
