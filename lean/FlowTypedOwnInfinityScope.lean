import FlowTypedStoragePresence
import FlowTypedCtorNewData
import FlowAnnexConflictResolve
import Test262TypedOwnInfinity

/-! A missing exotic key skips the unscopables lookup. Resolve the
remaining frame and global records in order and fetch the observed
binding. Separately check the ordinary object projection used by the
original with-environment proof at the same heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinityComposition
open TypedOwnInfinity
open Objects (Heap)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open TypedInputCells (State)
open GeneratorMeta (V key num)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
variable {p : TypedOwnInfinity.Program} {e : Element} {v : Nat}
open Objects.Compound
open AnnexConflictComposition (resolve resolve_iff)
open Flow.ObjectEffect (lift atomic)
variable {x : String} {answer : V} {le : Bool} {data : Bytes}

def rest : List Env.Record := [.frame 0,.object 2 false]

def probe (e : Element) (le : Bool) (data : Bytes) (v : Nat) (x : String) (answer : V) :
    Code Unit Unit :=
  let h := projection v
  (executeAt (TypedStorage.has ⟨failed e,le,data⟩ (key x) h.nodes.length) h false h).bind fun _ =>
    (executeAt (resolve (context x) rest) h (.normal (some (fallback x))) h).bind fun _ =>
      executeAt (lift fun s => Env.read (context x) s (some (fallback x))) h
        (.normal (fallback x,answer)) h

def Miss (v : Nat) (x : String) :=
  Trace (lift fun s => Env.has (context x) s (.object 0 true)) (projection v)
    (.normal false) (projection v)

theorem miss_iff : Miss v x ↔ Env.has (context x) (projection v) (.object 0 true) =
    some (.normal false,projection v) :=
  Flow.Effect.Implements.trace (atomic _)

theorem outer_iff :
    (Miss v x ∧ ∀ le data, Trace (probe e le data v x answer) () () ()) ↔
      Outer e v x answer := by
  have split (m : Miss v x) (le : Bool) (data : Bytes) :
      Trace (probe e le data v x answer) () () () ↔
        TypedArrayIndex.has ⟨failed e,le,data⟩ (projection v) (key x)
          (projection v).nodes.length = some false ∧
        Env.Resolves (context x) (projection v) scope
          (.normal (some (fallback x)),projection v) ∧
        Env.read (context x) (projection v) (some (fallback x)) =
          some (.normal (fallback x,answer),projection v) := by
    dsimp only [probe]
    rw [followed,executeAt_iff,followed,executeAt_iff,executeAt_iff,← Env.resolve_iff,
      scope,Env.resolve,miss_iff.mp m]
    exact and_congr TypedStorage.has_iff (and_congr
      ((resolve_iff (records:=rest)).trans Env.resolve_iff.symm)
      (Flow.Effect.Implements.trace (atomic _)))
  constructor
  · rintro ⟨m,tr⟩
    obtain ⟨_,owner,value⟩ := (split m false zeros).mp (tr _ _)
    exact ⟨fun le b => ((split m le b).mp (tr le b)).1,miss_iff.mp m,owner,value⟩
  · intro o
    have m := miss_iff.mpr o.noMask
    exact ⟨m,fun le b => (split m le b).mpr ⟨o.exotic le b,o.owner,o.value⟩⟩

end JsProof.Test262.TypedOwnInfinityComposition
