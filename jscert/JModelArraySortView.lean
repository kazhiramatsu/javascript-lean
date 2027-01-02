import JModelArraySortVisit
import FlowTypedSortResizeCommand
import Test262ArraySortResizeFlow

/-!
Array.prototype.sort borrowed by a resizable typed view. The actual
sequence of scalars gathered by indexed reads is sorted once. The same
permutation determines both the ordinary indexed actions and the byte
store, with no suffix of deletions. Invalidated views have length zero.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SortViews
open Test262
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image owner)
open IteratorResizeCallback (cells)
open IteratorResizeEdit (Memory memory Packet)
open TypedSortResize (Order Context)
open ArraySortBorrow (Captured ops list request plan)
open ArraySortResize (callback keys grade cmp lift Invoked)
open Objects.TypedArrays.NatSort (Sorted)
open TypedSortResizeComposition (Stored stored_iff stored_trace store unchanged_size)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {how : TypedSortResize.Order} {c : Context}

def Transfer (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (how : TypedSortResize.Order) (t : Buffer) (d : Block) (ys : Packet) :=
  Sorted (format e).big (grade how) (list r s) ys (cmp (format e).big how) ∧
  SortPhases.Arranged (plan (cells r s) (keys how)) (memory s)
    (lift (format e).big (list r s)) (lift (format e).big ys) ∧
  Stored r e le 0 ys s b t d ∧ Trace (store r e 0 ys) (memory s) () (memory t) ∧
  Series.Path (ArrayActions.Move (IteratorResizeEdit.ops r (format e).big))
    (memory s) (Objects.ArraySort.puts owner 0 (lift (format e).big ys)) (memory t)

theorem transfer_iff {ys} : Transfer r s e le b how t d ys ↔
    Sorted (format e).big (grade how) (list r s) ys (cmp (format e).big how) ∧
    TypedSortResize.Writes r e le 0 ys s b t d := by
  constructor
  · exact fun ok => ⟨ok.1,stored_iff.mp ok.2.2.1⟩
  · rintro ⟨ord,put⟩
    have order := ord.stable
    rw [Objects.TypedArrays.Order.InOrder,Objects.TypedArrays.NatSort.unpack,
      Objects.TypedArrays.NatSort.unpack] at order
    have byteStore := stored_iff.mpr put
    exact ⟨ord,SortPhases.arranged_iff.mpr order,byteStore,stored_trace byteStore,
      ArrayActions.range_iff.mp (RangeWalk.run_iff.mpr (ArraySortResize.puts put))⟩

structure Invocation (c : Context) (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (how : TypedSortResize.Order) (t : Buffer) (d : Block) : Prop where
  enabled : how.enabled c = true
  entry : Captured r e le s b (callback how) (keys how) (list r s)
  moved : ∃ ys, Transfer r s e le b how t d ys
  phases : SortPhases.OrderedRun (ops r (format e).big (callback how) (keys how)) (memory s)
    (request (callback how)) (.object owner) (memory t) (cells r s)

theorem invocation_iff : Invocation c r s e le b how t d ↔ Invoked c r s e le b how t d :=
  ⟨fun ok => ⟨ok.enabled,ok.entry,(exists_congr fun _ => transfer_iff).mp ok.moved,
    SortPhases.ordered_iff.mp ok.phases⟩,
   fun ok => ⟨ok.declared,ok.entry,(exists_congr fun _ => transfer_iff).mpr ok.values,
    SortPhases.ordered_iff.mpr ok.ordinary⟩⟩

theorem actual (ok : Invocation c r s e le b how t d) :
    (r.record e b).length.getD 0 = cells r s ∧ t.size = s.size ∧
    Series.Path (SortPhases.Visit (ops r (format e).big (callback how) (keys how))
        (plan (list r s).length (keys how))) (memory s,[])
      (SortPhases.indices 0 (list r s).length) (memory s,lift (format e).big (list r s)) := by
  obtain ⟨_,put⟩ := ok.moved
  exact ⟨ok.entry.length.trans (TypedSortResize.column_length ..),
    unchanged_size put.2.2.1,
    (SortPhases.path_iff.mp (SortPhases.collected_iff.mpr ok.entry.scanned)).2⟩

theorem invalid (ok : Invocation c r s e le b how t d) (bad : r.length s.size = none) :
    list r s = [] ∧ cells r s = 0 ∧ t = s ∧ d = b := by
  obtain ⟨ys,put⟩ := ok.moved
  have empty := (ArraySortBorrow.outside ok.entry.image bad).1
  have order := put.1.same
  rw [empty] at order
  have zero := List.eq_nil_of_length_eq_zero order.length_eq
  subst ys
  have eq := put.2.2.1
  rw [Stored] at eq
  exact ⟨empty,by rw [cells,bad]; rfl,eq.1.symm,eq.2.symm⟩

end JsProof.JSCert.Registered.SortViews
