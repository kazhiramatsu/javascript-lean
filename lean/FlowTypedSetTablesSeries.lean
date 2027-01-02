import FlowTypedSetTablesEntry
import FlowTypedTransferBatch
import Test262TypedSetTables

/-! A batch reuses exactly the same source bytes in all rows for a given
byte order. Each row gets a separate target and final storage. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTablesComposition
open TypedSetTables
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {s : Source} {f : Factory} {e : Element} {p : TypedSetTables.Program}
open TypedCtorNewComposition (expect expect_iff)
open TypedTransferPlans (each)
open TypedArrayFactoryComposition (followed)
variable {bch : Batch} {rs ts : List Entry} {bs : List Batch}

def Rows (s : Source) (e : Element) (f : Factory) (le : Bool) (h : Bytes)
    (rs : List Entry) := ∀ r ∈ rs, ∃ dst last, Row s r e f le h dst last

theorem rows_iff : Rows s e f le h rs ↔ Series s e f le h rs := by
  have loop : Series s e f le h rs ↔
      ∀ r ∈ rs, ∃ dst last, Completed s r e f le h dst last := by
    apply each .done _ rs
    intro r tail
    constructor
    · intro ok
      cases ok with | next head rest => exact ⟨⟨_,_,head⟩,rest⟩
    · rintro ⟨⟨_,_,head⟩,rest⟩; exact .next head rest
  rw [loop]
  constructor
  · intro check r hit
    obtain ⟨d,t,row⟩ := check r hit
    exact ⟨d,t,row_iff.mp row⟩
  · intro check r hit
    obtain ⟨d,t,row⟩ := check r hit
    exact ⟨d,t,row_iff.mpr row⟩

theorem rows_append :
    Rows s e f le h (rs ++ ts) ↔ Rows s e f le h rs ∧ Rows s e f le h ts := by
  constructor
  · intro ok
    exact ⟨fun r m => ok r (List.mem_append.mpr (.inl m)),
      fun r m => ok r (List.mem_append.mpr (.inr m))⟩
  · rintro ⟨left,right⟩ r m
    exact (List.mem_append.mp m).elim (left r) (right r)

def shapes (f : Factory) (e : Element) (bch : Batch) : Code Unit Unit :=
  (expect (bch.rows.isEmpty = false)).bind fun _ =>
    Flow.Series.compile (fun r => expect ((r.target e f).length = some r.expected.length)) bch.rows

def Observed (f : Factory) (e : Element) (bch : Batch) :=
  ∀ le, ∃ h, SourceReady e f le h bch.source ∧ Rows bch.source e f le h bch.rows

theorem nonempty {α : Type} {xs : List α} :
    Trace (expect (xs.isEmpty = false)) () () () ↔ xs ≠ [] := by
  rw [expect_iff]
  cases xs with
  | nil => exact ⟨fun h => (nomatch h),fun no => (no rfl).elim⟩
  | cons => exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩

theorem observed_iff :
    (Trace (shapes f e bch) () () () ∧ Observed f e bch) ↔ Successful bch e f := by
  rw [shapes,followed,nonempty,TypedArrayVisits.each]
  constructor
  · rintro ⟨⟨live,_⟩,seen⟩
    refine ⟨live,fun le => ?_⟩
    obtain ⟨h,src,rows⟩ := seen le
    exact ⟨h,source_iff.mp src,rows_iff.mp rows⟩
  · rintro ⟨live,ok⟩
    refine ⟨⟨live,fun r m => ?_⟩,fun le => ?_⟩
    · obtain ⟨h,_,series⟩ := ok false
      obtain ⟨_,_,row⟩ := rows_iff.mpr series r m
      exact row.2.2.1
    · obtain ⟨h,src,rows⟩ := ok le
      exact ⟨h,source_iff.mpr src,rows_iff.mpr rows⟩

theorem groups_iff :
    (Trace (Flow.Series.compile (shapes f e) bs) () () () ∧ ∀ b ∈ bs, Observed f e b) ↔
      RunsAll e f bs := by
  have loop : RunsAll e f bs ↔ ∀ b ∈ bs, Successful b e f := by
    apply each .done _ bs
    intro x xs
    exact ⟨fun ok => by cases ok with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  rw [loop,TypedArrayVisits.each]
  exact ⟨fun ⟨run,side⟩ b m => observed_iff.mp ⟨run b m,side b m⟩,
    fun ok => ⟨fun b m => (observed_iff.mpr (ok b m)).1,
      fun b m => (observed_iff.mpr (ok b m)).2⟩⟩

end JsProof.Test262.TypedSetTablesComposition
