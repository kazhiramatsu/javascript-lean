import Test262SmTypedOffsetView

/-!
The pinned wrapper performs two constructions. The temporary donor uses the supplied ArrayBuffer. The final view uses a fresh SharedArrayBuffer of the full byte size and the exact original subrange. Indexed stores copy every positive zero before the wrapper checks the backing identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open SmTypedAcross (Instantiated instantiated Result)
open SmTypedClone (Holds written observed)

def baseId (c : Ctor) (id : Nat) := if c.shared then id + 100 else id

structure Allocation (c : Ctor) (count off n id backing source : Nat) : Prop where
  function : Instantiated c
  original : Width c.element count false
  donor : Region c.element count off n (baseId c id) source
  wrapped : c.shared = true → backing ≠ source ∧ baseId c id ≠ id ∧
    Width c.element count true ∧
    HarnessSelf.equal (.object (view c.element count off n id backing).view.buffer)
      (.object backing) = true
  standard : c.shared = false → backing = source ∧ baseId c id = id
  result : Region c.element count off n id backing
  cells : ∀ le, SmTypedAcross.Result (view c.element count off n (baseId c id) source)
    (view c.element count off n id backing) c.shared (blank n) le zeros zeros

theorem primitive (e : Element) :
    TypedArrayIndex.converted e (cell 0) = .primitive (cell 0) := by
  cases e <;> rfl

theorem allocated (c : Ctor) (ok : Numeric c.element)
    (count off n id backing source : Nat)
    (size : Fits c.element count) (small : count ≤ 4096) (many : n ≤ 4096)
    (aligned : off % c.element.bytes = 0) (room : off + n*c.element.bytes ≤ count*c.element.bytes)
    (selected : c.shared = true → backing ≠ source) (alias : c.shared = false → backing = source) :
    Allocation c count off n id backing source := by
  refine ⟨instantiated _,SmTypedAcross.width size false,attach _ _ _ _ _ _ small many aligned room,
    ?_,?_,attach _ _ _ _ _ _ small many aligned room,?_⟩
  · intro h
    refine ⟨selected h,?_,SmTypedAcross.width size true,?_⟩
    · rw [baseId,h]
      exact Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
    · exact (HarnessSelf.same_iff ..).mpr rfl
  · intro h
    exact ⟨alias h,by rw [baseId,h];rfl⟩
  · intro le
    let a := view c.element count off n (baseId c id) source
    let b := view c.element count off n id backing
    have before := observed (SmTypedDense.replicated a ok le 0 n)
    cases share : c.shared with
    | false =>
      refine .plain rfl ?_ before
      rw [alias share,baseId,share]
      rfl
    | true =>
      have apart : a.view.buffer ≠ b.view.buffer := Ne.symm (selected share)
      have fill := SmTypedDense.replicated b ok le 0 n
      have same : ∀ x ∈ blank n, TypedArrayIndex.converted b.view.element x = .primitive x := by
        intro x mem
        rw [(List.mem_replicate.mp mem).2]
        exact primitive _
      obtain ⟨writes,frame⟩ := written apart before same fill
      exact .wrapped rfl ⟨before,fill,writes,apart,frame,observed fill⟩

end JsProof.Test262.SmTypedOffset
