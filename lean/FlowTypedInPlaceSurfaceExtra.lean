import FlowTypedInPlaceSurfaceOverride
import FlowTypedStorageRead

/-! Keep ordinary string and symbol keys on the instance. Check the
two intermediate heaps as well as the complete write series. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
open TypedInPlaceSurface.Ordinary (first next done output Memory)
open TypedArrayOrdinary (allowed start call)
open GeneratorMeta (key)
open TypedArrayIndex (Snapshot)

def set (item : Key × Datum) := write call 0 item.1 (.primitive item.2) 4

def store (v : Fields) (i : Nat) :=
  Flow.Series.compile set [(propA,v.foo),(propB,v.bar),(symbol i,v.tag)]

def Stored (v : Fields) (i : Nat) :=
  (allowed propA = true ∧ allowed propB = true ∧ allowed (symbol i) = true) ∧
  Trace (set (propA,v.foo)) start () (start.setNode 0 (first v)) ∧
  Trace (set (propB,v.bar)) (start.setNode 0 (first v)) () (start.setNode 0 (next v)) ∧
  Trace (set (symbol i,v.tag)) (start.setNode 0 (next v)) () (output v i) ∧
  (done v i).own (key "reverse") = none ∧ (done v i).prototype = some 1

theorem stored_iff : Stored v i ↔ Ordinary.Added v i :=
  ⟨fun ⟨names,a,b,c,stable⟩ => ⟨names,write_iff.mp a,write_iff.mp b,write_iff.mp c,stable⟩,
   fun ok => ⟨ok.names,write_iff.mpr ok.foo,write_iff.mpr ok.bar,
     write_iff.mpr ok.tag,ok.stableMethod⟩⟩

theorem installed (h : Stored v i) : Trace (store v i) start () (output v i) := by
  obtain ⟨_,a,b,c,_⟩ := h
  exact Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp a,
    Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp b,
      Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp c,.done⟩⟩⟩)

def Got (a : Snapshot) (h : Memory) (k : Key) (x : Datum) :=
  TypedStorage.Read call a h k (.object a.record.id) 4 (.normal (.primitive x)) h

theorem got_iff {a : Snapshot} {h : Memory} {k : Key} :
    Got a h k x ↔ Ordinary.Got a h k x := TypedStorage.read_iff

def Visible (a : Snapshot) (v : Fields) (i : Nat) :=
  Got a (output v i) propA v.foo ∧ Got a (output v i) propB v.bar ∧
    Got a (output v i) (symbol i) v.tag

theorem visible_iff {a : Snapshot} : Visible a v i ↔ Ordinary.Projected a v i :=
  and_congr got_iff (and_congr got_iff got_iff)

end JsProof.Test262.TypedInPlaceSurfaceComposition
