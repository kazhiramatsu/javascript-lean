import FlowTypedSortRun

/-! Retain all encodings admitted by the final history. The canonical
encoding is itself admitted, so the execution obligation has a witness
even when the caller does not supply one. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortComposition
open TypedSort
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Admits Update History)
open TypedArrayStates (Layout target targetId)
open Objects.ArraySort (Keyer)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le via : Bool} {n : Nat} {l : Layout} {w : Witness}
  {c : Comparator} {key : Keyer} {xs ys : Column} {s t : Objects.DataViews.History} {r : TypedSort.Row}
open Objects.Value (primitive)
variable {out : Objects.Completion Objects.Value} {next : Option Comparator}

def Loaded (w : Witness) (le : Bool) (s : Objects.DataViews.History) (xs : Column) :=
  Named xs.length ∧ w.length = some xs.length ∧ (∀ u ∈ s, u.Valid) ∧
    ∀ pick, Admits pick s → TypedStorage.Image (snap w le s pick) xs

theorem loaded_iff : Loaded w le s xs ↔ Filled w le s xs :=
  ⟨fun ⟨a,b,c,seen⟩ => ⟨a,b,c,fun p h => TypedStorage.image_iff.mp (seen p h)⟩,
    fun old => ⟨old.names,old.size,old.valid,fun p h => TypedStorage.image_iff.mpr (old.image p h)⟩⟩

def Arranged (w : Witness) (le : Bool) (key : Keyer) (xs ys : Column)
    (s t : Objects.DataViews.History) (out : Objects.Completion Objects.Value) :=
  Loaded w le s xs ∧ Admits Objects.DataViews.Update.word t ∧
    (∀ pick, Admits pick t → Trace (run w le key pick xs.length)
      s (xs,ys.map primitive,ys,out) t) ∧ Loaded w le t ys

theorem arranged_iff : Arranged w le key xs ys s t out ↔
    Reordered w le key xs ys s t ∧ out = .normal (.object w.id) := by
  rw [Arranged,loaded_iff,loaded_iff]
  constructor
  · rintro ⟨ready,ok,all,final⟩
    obtain ⟨_,sorted,written,result⟩ := run_iff.mp (all _ ok)
    exact ⟨⟨ready,fun _ h => (run_iff.mp (all _ h)).1,sorted,written,final,ok⟩,result⟩
  · rintro ⟨old,rfl⟩
    exact ⟨old.earlier,old.admissible,fun p h => run_iff.mpr
      ⟨old.collected p h,old.permutation,old.written,rfl⟩,old.returned⟩

def Sorted (w : Witness) (le : Bool) (c : Comparator) (xs ys : Column)
    (s t : Objects.DataViews.History) (out : Objects.Completion Objects.Value) :=
  Arranged w le (c.keyer w.view.element) xs ys s t out

theorem sorted_iff : Sorted w le c xs ys s t out ↔ Completes w le c xs ys s t out := by
  rw [Sorted,arranged_iff]
  constructor
  · rintro ⟨ok,rfl⟩; exact .self ok
  · intro ok; cases ok with | self old => exact ⟨old,rfl⟩

def Again (w : Witness) (le : Bool) (ys : Column) (t : Objects.DataViews.History) :
    Option Comparator → Prop
  | none => True
  | some cmp => ∃ u, Sorted w le cmp ys ys t u (.normal (.object w.id))

theorem again_iff : Again w le ys t next ↔ Repeated w le ys t next := by
  cases next with
  | none => exact Iff.rfl
  | some _ => exact exists_congr fun _ => sorted_iff

end JsProof.Test262.TypedSortComposition
