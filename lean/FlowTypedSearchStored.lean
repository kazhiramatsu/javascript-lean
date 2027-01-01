import FlowTypedSearchAllocate

/-!
Read the record length and every initialized cell from the generated
byte map. This check uses the typed slot length even when the script
defines ordinary properties named length.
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


def contents (a : Snapshot) (i : Nat) : Column → Code Unit Unit
  | [] => .done ()
  | v::vs => Flow.Linear.require (a.value i = .primitive v) (contents a (i+1) vs)

theorem contents_iff {i : Nat} :
    Trace (contents a i col) () () () ↔
    ∀ j x, ByteConversions.atIndex col j = some x → a.value (i+j) = .primitive x := by
  induction col generalizing i with
  | nil =>
    constructor
    · intro _ j x bad; cases bad
    · intro _; exact Flow.VM.execution_iff.mpr .done
  | cons v vs ih =>
    rw [contents,required,ih]
    constructor
    · rintro ⟨first,tail⟩ j x seen
      cases j with
      | zero => cases seen; exact first
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact tail j x seen
    · intro all
      refine ⟨all 0 v rfl,?_⟩
      intro j x seen
      rw [Nat.succ_add,← Nat.add_succ]
      exact all (j+1) x seen

def inspect (a : Snapshot) (col : Column) : Code Unit Unit :=
  Flow.Linear.require (a.record.length = some col.length) (contents a 0 col)

theorem inspect_iff : Trace (inspect a col) () () () ↔ Stored a col := by
  rw [inspect,required,contents_iff]
  constructor
  · rintro ⟨len,reads⟩
    refine ⟨len,?_⟩
    intro i x seen
    have atI := reads i x seen
    rw [Nat.zero_add] at atI
    exact atI
  · intro ready
    refine ⟨ready.size,?_⟩
    intro i x seen
    rw [Nat.zero_add]
    exact ready.reads i x seen

theorem same_stored {src dst : Bytes} {w : Witness}
    (ok : Stored ⟨w,le,src⟩ col) (eq : TypedFill.Same src dst) :
    Stored ⟨w,le,dst⟩ col :=
  ⟨ok.size,fun i x atI => (TypedFill.same_value eq w le i).symm.trans (ok.reads i x atI)⟩

end JsProof.Test262.TypedSearchComposition
