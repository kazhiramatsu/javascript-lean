import FlowTypedSetSlotsGetter
import FlowTypedIndexQuery
import Test262TypedInternal

/-! Install three genuine length shadows and test the own getter
in isolation. During the real loop the counter follows numeric keys. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternalComposition
open TypedInternal
open TypedSpecies (Input original)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features visits_iff)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open GeneratorMeta (key)
variable {p : TypedInternal.Program} {a : Input} {e : Element} {le : Bool}
  {mem : Bytes} {s : Snapshot} {i n : Nat}
open TypedCallbackLength (Shadow ownBase parent concrete hypothetical observed installed)
open TypedSetSlotsComposition (put put_iff)
open Objects.Assign (lengthKey indexKey)
open TypedArrayIndexComposition (own own_iff)
variable {k : Objects.Key}

def Hooks (e : Element) (k : Objects.Key) :=
  let h := hypothetical e .counted false
  let out := observed h .counted
  (∃ t, Trace (put lengthKey (Shadow.counted.fields 2)) parent () t ∧ Preserves k parent t) ∧
  (∃ t, Trace (put lengthKey (Shadow.counted.fields 1)) (concrete e) () t ∧
    Preserves k (concrete e) t) ∧
  Trace (put lengthKey (Shadow.counted.fields 0 false)) (ownBase e) () (installed e .counted false) ∧
  TypedIntrinsic.Read Shadow.counted.get h 0 lengthKey 1 out.1 out.2 ∧
  Preserves k (ownBase e) (installed e .counted false)

theorem hooks_iff : Hooks e k ↔ Installed e k := by
  unfold Hooks
  dsimp only
  constructor
  · rintro ⟨⟨c,first,f⟩,⟨d,second,g⟩,own,control,stable⟩
    have basic := TypedCallbackLength.installation e .counted false
    exact ⟨⟨c,put_iff.mp first,f⟩,⟨d,put_iff.mp second,g⟩,
      ⟨basic.routed,put_iff.mp own,TypedIntrinsic.trace_iff.mp control,basic.unchanged⟩,stable⟩
  · intro ok
    obtain ⟨c,first,f⟩ := ok.common
    obtain ⟨d,second,g⟩ := ok.ownProto
    exact ⟨⟨c,put_iff.mpr first,f⟩,⟨d,put_iff.mpr second,g⟩,
      put_iff.mpr ok.localGetter.applied,TypedIntrinsic.trace_iff.mpr ok.localGetter.control,
      ok.stable⟩

def Absent (s : Snapshot) (i : Nat) :=
  ∀ (S : Type) (h : Objects.Heap S), Trace (own s h (indexKey i)) () none ()

theorem absent_iff : Absent s i ↔ Outside s i :=
  ⟨fun run S h => own_iff.mp (Flow.Linear.Query.trace.mp (run S h)),
    fun ok S h => Flow.Linear.Query.trace.mpr (own_iff.mpr (ok S h))⟩

def counter (i : Nat) : Nat → Code Nat Unit
  | 0 => .done ()
  | n+1 => .read fun v =>
      .write (if indexKey i = lengthKey then v+1 else v) (counter (i+1) n)

theorem counter_iff {start stop : Nat} :
    Trace (counter i n) start () stop ↔ count i n start = stop := by
  rw [Trace,Flow.VM.execution_iff]
  induction n generalizing i start with
  | zero =>
    rw [counter,count,Flow.Runs.done_iff]
    exact ⟨And.right,fun h => ⟨rfl,h⟩⟩
  | succ n ih => rw [counter,count,Flow.Runs.read_iff,Flow.Runs.write_iff,ih]

end JsProof.Test262.TypedInternalComposition
