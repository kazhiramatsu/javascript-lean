import JModelArraySortVisit
import Test262ArrayAlphabet

/-!
The source certificate retains evidence of key coercions and stable
arrangement. Its reads and the actual sort have the very same plan,
values and read heap. Both write paths reach the same final heap. The
certificate does not prescribe the intermediate permutation witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SortAlphabet
open Test262 Test262.ArrayAlphabet
open IteratorCells (Memory)
open ArrayFlat (Reads)
open ArrayActions (Move)
open SortPhases (indices Visit)
variable {p : ArrayAlphabet.Program} {h t : Memory}

def Sorted (p : ArrayAlphabet.Program) (h z : Memory) :=
  Reads h p.receiver sortKey method ∧ z.extra.bad = false ∧
  ∃ plan u live xs certificate ordered,
    SortPhases.Prepared p.sorting h p.request (.normal plan) u ∧
    plan.key = p.rank ∧
    Series.Path (Visit p.sorting plan) (u,[]) (indices 0 plan.length) (live,xs) ∧
    Certified p live xs certificate ∧
    Series.Path (Move p.sorting.range) live (Objects.ArraySort.script plan certificate) z ∧
    SortPhases.Arranged plan live xs ordered ∧
    Series.Path (Move p.sorting.range) live (Objects.ArraySort.script plan ordered) z

theorem sorted_iff : Sorted p h t ↔ p.Executed h t := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨plan,u,live,xs,certificate,ys,prep,_,read,keys,put,chosen,writes⟩
    have ready := SortPhases.prepared_iff.mp prep
    have visits := SortPhases.collected_iff.mp (SortPhases.path_iff.mpr ⟨rfl,read⟩)
    have commit := RangeWalk.run_iff.mp (ArrayActions.range_iff.mpr writes)
    exact ⟨plan,u,live,xs,certificate,plan.length,ready,visits,keys,
      RangeWalk.run_iff.mp (ArrayActions.range_iff.mpr put),
      .ordered ready visits (SortPhases.arranged_iff.mp chosen) commit⟩
  · rintro ⟨plan,u,live,xs,certificate,n,prep,read,keys,put,sort⟩
    obtain ⟨_,_,_,_,ys,ready,values,arranged,_,_,writes⟩ := SortPhases.ordered_iff.mpr sort
    cases Option.some.inj (prep.symm.trans (SortPhases.prepared_iff.mp ready))
    cases read.deterministic (SortPhases.collected_iff.mp values)
    obtain ⟨rfl,path⟩ := SortPhases.path_iff.mp values
    exact ⟨plan,u,live,xs,certificate,ys,ready,prepare_key prep,path,keys,
      ArrayActions.range_iff.mp (RangeWalk.run_iff.mpr put),arranged,writes⟩

def Seen (p : ArrayAlphabet.Program) :=
  ∃ z h g t, p.objects = some h ∧ Installed h g p.record ∧
    Sorted p g t ∧ Tagged t z p.record ∧ p.Compared z

theorem seen_iff : Seen p ↔ Passed p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr sorted_iff Iff.rfl

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SortAlphabet
