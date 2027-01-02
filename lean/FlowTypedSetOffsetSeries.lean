import FlowTypedSetOffsetRow
import FlowTypedTransferBatch

/-! The row schedule allocates every destination in order. A fixed
source remains available unchanged across the whole list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffsetComposition
open TypedSetOffset
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (remote End)
open Objects.DataViews (Bytes)
open TypedSetCopy (slots load)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code effect sequence isolate)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Arg} {i : Nat}
  {f : Factory} {e : Element} {k : Family} {xs ys : Column} {s : Supply} {r : Row}
  {p : TypedSetOffset.Program}
open TypedSetTablesComposition (SourceReady source_iff)
open TypedArrayFactoryComposition (build actual build_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedTransferPlans (each)
variable {rs ts : List Row}

def allocate (f : Factory) (e : Element) (r : Row) : Code Unit Unit :=
  let q := TypedArraySetup.Request.via r.initial.length
  assertResult (build q e f) (actual q e f)

theorem allocated (ok : Invoked k e f le h r s) :
    Trace (allocate f e r) () () () := by
  unfold allocate
  dsimp only
  rw [assert_iff,build_iff,and_iff_left rfl]
  cases ok with
  | literal _ _ ordinary | first _ _ ordinary | second _ _ ordinary =>
    obtain ⟨_,_,_,_,_,_,_,_,built⟩ := ordinary.calls
    exact built.allocated
  | typed _ _ written =>
    obtain ⟨_,_,_,_,row,_⟩ := written.ran
    exact row.initial.original.prepared.allocated

def Rows (k : Family) (e : Element) (f : Factory) (le : Bool) (h : Bytes)
    (s : Supply) (rs : List Row) := ∀ r ∈ rs, Routed k e f le h r s

theorem rows_iff : Rows k e f le h s rs ↔ Series k e f le h s rs := by
  have loop : Series k e f le h s rs ↔ ∀ r ∈ rs, Invoked k e f le h r s := by
    apply each .done _ rs
    intro x xs
    exact ⟨fun ok => by cases ok with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  rw [loop]
  exact ⟨fun ok r m => routed_iff.mp (ok r m),fun ok r m => routed_iff.mpr (ok r m)⟩

theorem append :
    Rows k e f le h s (rs ++ ts) ↔ Rows k e f le h s rs ∧ Rows k e f le h s ts := by
  constructor
  · intro ok
    exact ⟨fun r m => ok r (List.mem_append.mpr (.inl m)),
      fun r m => ok r (List.mem_append.mpr (.inr m))⟩
  · rintro ⟨left,right⟩ r m
    exact (List.mem_append.mp m).elim (left r) (right r)

def Prepared (e : Element) (f : Factory) (le : Bool) (h : Bytes) : Supply → Prop
  | .fixed xs => SourceReady e f le h (stored xs) ∧
    Trace (expect ((stored xs).ready e = true)) () () ()
  | _ => True

theorem prepared_iff : Prepared e f le h s ↔ s.ready e f le h := by
  cases s with
  | fixed => rw [Prepared,Supply.ready,source_iff,expect_iff]
  | _ => exact Iff.rfl

def Full (p : TypedSetOffset.Program) (f : Factory) (e : Element) :=
  ∀ le, ∃ h, Prepared e f le h p.how ∧ Rows p.kind e f le h p.how p.rows

theorem instance_iff :
    (Trace (Flow.Series.compile (allocate f e) p.rows) () () () ∧ Full p f e) ↔
      Instance p f e := by
  rw [TypedArrayVisits.each]
  constructor
  · rintro ⟨_,ok⟩ le
    obtain ⟨h,src,rows⟩ := ok le
    exact ⟨h,prepared_iff.mp src,rows_iff.mp rows⟩
  · intro ok
    have full : Full p f e := by
      intro le
      obtain ⟨h,src,rows⟩ := ok le
      exact ⟨h,prepared_iff.mpr src,rows_iff.mpr rows⟩
    obtain ⟨_,_,rows⟩ := full false
    exact ⟨fun r m => allocated (routed_iff.mp (rows r m)),full⟩

end JsProof.Test262.TypedSetOffsetComposition
