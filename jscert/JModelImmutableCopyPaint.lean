import JModelImmutableTransfer
import FlowBufferMoveBytes
import Test262BufferCopy

/-!
The byte painter works for either endianness. Characterize the full
set of possible stores by pointwise agreement with the VM execution.
An empty program must keep the original byte map itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableCopyPaint
open Test262 Test262.BufferCopy Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Move Objects.DataViews
open AsyncMachine (Ends)
open Flow.Linear (Code)
open BufferMoveComposition (fill fill_eq encoded)

variable {id i v word : Nat} {le : Bool} {h g k d t : Bytes} {a : Span} {vs : List Nat}

def Same (a b : Bytes) := ∀ id pos, a id pos = b id pos

theorem relabel (fromEq : Same h g) (toEq : Same k d) (s : Stores a word h k) :
    Stores a word g d :=
  ⟨fun i hi => (toEq _ _).symm.trans (s.inside i hi),
    fun j x away => (toEq _ _).symm.trans ((s.outside j x away).trans (fromEq _ _))⟩

theorem advance (equal : Same h g)
    (enc : Format.uint8.encode (sizeValue v) = some (word,false))
    (store : Stores (lane id i le) word h k) :
    ∃ t, Move.write id i v g = some t ∧ Same k t := by
  let t := (lane id i true).write word g
  have step : Move.write id i v g = some t := by rw [Move.write,enc]
  obtain ⟨w,enc',update⟩ := write_stores step le
  rw [enc] at enc'
  cases enc'
  exact ⟨t,step,(relabel equal (fun _ _ => rfl) store).unique update⟩

theorem paints (p : Painted id le i vs h k) (equal : Same h g) :
    ∃ t, paint id i vs g = some t ∧ Same k t := by
  induction p generalizing g with
  | nil => exact ⟨g,rfl,equal⟩
  | cons enc store _ ih =>
    obtain ⟨u,first,same⟩ := advance equal enc store
    obtain ⟨t,others,aligned⟩ := ih same
    exact ⟨t,by rw [paint,first]; exact others,aligned⟩

theorem last_store (p : Painted id le i vs h k)
    (same : Same t k) (empty : vs = [] → t = k) : Painted id le i vs h t := by
  induction p with
  | nil => rw [empty rfl]; exact .nil
  | @cons v w i h u vs k enc store more ih =>
    cases vs with
    | nil =>
      cases more
      exact .cons enc (relabel (fun _ _ => rfl) (fun i j => (same i j).symm) store) .nil
    | cons => exact .cons enc store (ih same (fun bad => nomatch bad))

def PaintedBy (id i : Nat) (vs : List Nat) (h k : Bytes) :=
  ∃ t, Ends (fill id i vs) h () t ∧ Same k t ∧ (vs = [] → k = t)

theorem painted_iff : PaintedBy id i vs h k ↔ Painted id le i vs h k := by
  constructor
  · rintro ⟨t,done,same,empty⟩
    exact last_store (encoded done le) same empty
  · intro p
    obtain ⟨t,done,same⟩ := paints p (fun _ _ => rfl)
    refine ⟨t,?_,same,?_⟩
    · rw [AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]
      exact done
    · rintro rfl
      cases p
      cases done
      rfl

end JsProof.JSCert.Registered.ImmutableCopyPaint
