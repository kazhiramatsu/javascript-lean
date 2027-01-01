import FlowTypedSearchQueries
import FlowTypedFillSelect

/-!
The relational initializer allows any representation of a byte map
with the prescribed values. Replace it by the exact map produced by the
Flow write sequence. Every indexed probe on that map has the same
answer, including detached reads and ordinary fallback keys.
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


open TypedArrays (Witness)
open DataViews (Bytes)
open TypedFill (Same same_has same_get)
variable {w : Witness} {le : Bool} {src dst : Bytes}

theorem same_read (eq : Same src dst) (get : Calls A) (fuel index : Nat) (h : Heap A) :
    ArraySearch.read (indexed ⟨w,le,src⟩ get fuel) h w.id (Assign.indexKey index) =
    ArraySearch.read (indexed ⟨w,le,dst⟩ get fuel) h w.id (Assign.indexKey index) := by
  unfold ArraySearch.read
  dsimp only [indexed]
  rw [same_get eq]

theorem probe_agrees {l r : ArraySearch.Ops A} {id : ObjectId} {index : Nat}
    (has : l.has h id (Assign.indexKey index) = r.has h id (Assign.indexKey index))
    (same : ∀ t, ArraySearch.read l t id (Assign.indexKey index) =
      ArraySearch.read r t id (Assign.indexKey index)) (m : Method) :
    ArraySearch.probe l m h id index = ArraySearch.probe r m h id index := by
  cases m with
  | includes => exact same h
  | indexOf | lastIndexOf =>
    unfold ArraySearch.probe
    dsimp only
    rw [has]
    apply continue_eq
    rintro ⟨seen,t⟩
    cases seen with
    | typeError | throwValue => rfl
    | normal ready =>
      cases ready with
      | false => rfl
      | true => exact same t

theorem same_probe (eq : Same src dst) (get : Calls A) (fuel index : Nat)
    (m : Method) (h : Heap A) :
    ArraySearch.probe (indexed ⟨w,le,src⟩ get fuel) m h w.id index =
    ArraySearch.probe (indexed ⟨w,le,dst⟩ get fuel) m h w.id index := by
  refine probe_agrees ?_ (same_read eq get fuel index) m
  dsimp only [indexed]
  rw [same_has eq]

theorem same_sites (eq : Same src dst) {getter : Calls A} {heap : Heap A} {fuel : Nat}
    {problem : Input Bool}
    (ok : Faithful (backing ⟨w,le,src⟩ getter heap fuel) problem false) :
    Faithful (backing ⟨w,le,dst⟩ getter heap fuel) problem false := by
  intro n off gone length converted j inside
  have step := ok n off gone length converted j inside
  let win := ArraySearch.window problem.method (n+1) off
  let atKey := win.index j
  change ArraySearch.probe (indexed (state ⟨w,le,dst⟩ gone) getter fuel)
    problem.method heap w.id atKey = _
  cases gone with
  | false => exact (same_probe (w := w) (le := le) eq _ _ _ _ _).symm.trans step
  | true =>
    exact (same_probe (w := {w with capacity := .detached}) (le := le)
      eq getter fuel atKey problem.method heap).symm.trans step

theorem same_call (eq : Same src dst) (ok : cb.Proved host col ⟨w,le,src⟩) :
    cb.Proved host col ⟨w,le,dst⟩ := by
  obtain ⟨needle,out,done,all⟩ := ok
  refine ⟨needle,out,done,?_⟩
  intro get h depth
  have run := all get h depth
  have stable := same_sites eq (snapshots_iff.mp (snapshots run))
  exact (TypedArrays.Search.run_iff stable).mp run.runs

theorem same_queries (eq : Same src dst) (ok : Queries col ⟨w,le,src⟩ host cs) :
    Queries col ⟨w,le,dst⟩ host cs := by
  induction ok with
  | done => exact .done
  | keep first _ ih => exact .keep (same_call eq first) ih
  | release one => exact .release (same_call eq one)

end JsProof.Test262.TypedSearchComposition
