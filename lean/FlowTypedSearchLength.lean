import FlowTypedSearchComplete

/-!
Optional length masking performs three independent descriptor writes.
The receiver control read sees zero, whereas search uses the internal
slot length even with the shadow in place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}
open TypedArrays (Element Witness)
open TypedArrayFamily (Features Family Factory Visits)
open DataViews (Bytes)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {f : Factory} {le : Bool} {family : Family} {data : Data}
  {mem : Bytes} {site : Site} {sites : List Site} {pr : TypedSearch.Program} {strict : Bool}


open TypedCallbackLength (Shadow ownBase concrete parent)
open Assign (lengthKey)

def patchLength (i : Nat) : Code Object Unit :=
  .read fun obj =>
    fetch (Properties.define obj lengthKey ((Shadow.data 0).fields i)) fun changed =>
      .write changed (.done ())

theorem edited {i : Nat} {obj result : Object} :
    Trace (patchLength i) obj () result ↔
    Properties.Applied obj lengthKey ((Shadow.data 0).fields i) result := by
  rw [Trace,trace_iff,patchLength,effect,Flow.Linear.lookup,← Properties.define_iff]
  cases Properties.define obj lengthKey ((Shadow.data 0).fields i) with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some updated =>
    change some ((),updated) = some ((),result) ↔ some updated = some result
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

def patchOne (i : Nat) (obj : Object) : Code Unit Unit :=
  (isolate obj (patchLength i)).bind fun _ => .done ()

theorem patch_iff {i : Nat} {obj : Object} :
    Trace (patchOne i obj) () () () ↔
    ∃ result, Properties.Applied obj lengthKey ((Shadow.data 0).fields i) result := by
  rw [Trace,Flow.VM.execution_iff,patchOne,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,updated⟩,⟨⟩,first,_⟩
    exact ⟨updated,edited.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp first).1)⟩
  · rintro ⟨updated,ok⟩
    exact ⟨((),updated),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (edited.mpr ok),rfl⟩,.done⟩

def mask (e : Element) (hide : Bool) : Code Unit Unit :=
  if hide then
    (patchOne 0 (ownBase e)).bind fun _ =>
    (patchOne 1 (concrete e)).bind fun _ =>
    patchOne 2 parent
  else .done ()

theorem mask_iff {hide : Bool} :
    Trace (mask e hide) () () () ↔ (hide = true → LengthEdits e) := by
  cases hide with
  | false => exact ⟨fun _ h => (nomatch h),fun _ => Flow.VM.execution_iff.mpr .done⟩
  | true =>
    rw [mask,ite_eq_left rfl,followed,followed,patch_iff,patch_iff,patch_iff]
    constructor
    · rintro ⟨⟨own,first⟩,⟨next,second⟩,last⟩ _
      have a := (Properties.define_iff.mpr first).symm.trans
        (Properties.define_iff.mpr (installed e).1.applied)
      have b := (Properties.define_iff.mpr second).symm.trans
        (Properties.define_iff.mpr (installed e).2.1)
      have eq := Option.some.inj a
      have ep := Option.some.inj b
      rw [eq] at first
      rw [ep] at second
      exact ⟨{(installed e).1 with applied:=first},second,last⟩
    · intro ok
      obtain ⟨own,next,last⟩ := ok rfl
      exact ⟨⟨_,own.applied⟩,⟨_,next⟩,last⟩

end JsProof.Test262.TypedSearchComposition
