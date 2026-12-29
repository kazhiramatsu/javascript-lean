import Test262TypedRABOffsetCapture

/-!
The result retains the same backing buffer. Constructor calls use the
regrown byte length. The getter projection and the species projection
use independent local object identifiers and the same view and capacity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Prepared Span)
open TypedArrays.Species (Arguments Produced)
open TypedSpecies (resultId)
open TypedRABCallback (source home selected choose)
open TypedArrayStates (bufferId targetId)
open TypedRABLength (Shape Created created)
open TypedArrayBrands (number)
open TypedGetter (Returned)
open TypedRABSpan (request ops Converted)
open IteratorSearch (Edit start update)
open Resizable (Block Resize resized)

def Program.target (p : Program) (c : Option Nat) : Witness :=
  ((p.shape (extent c)).layout .int8).record (.live p.capacity)

def Program.check (p : Program) (c : Option Nat) (q : Want) :=
  let out := p.shape (extent c)
  (p.shape c).aligned 1 p.capacity && out.aligned 1 p.capacity &&
    decide ((p.target c).length = some q.length) &&
    decide (out.read 1 p.capacity .byteOffset = some q.offset) &&
    decide (out.read 1 p.capacity .length = some q.length)

structure ResultView (p : Program) (c : Option Nat) (q : Want) : Prop where
  receiver : Created (p.shape c) .int8 p.capacity
  before : Captured p c
  construct : Created (p.shape (extent c)) .int8 p.capacity
  species : let dst := {p.target c with id:=resultId}
            Produced (TypedSpeciesDefault.returned 2 (p.args c) dst id)
              (source (p.gone c)) (p.args c) (home false) (.normal dst,selected false)
  internal : (p.target c).length = some q.length
  aliases : (p.target c).view.buffer = (p.gone c).view.buffer
  offset : Returned ((p.shape (extent c)).layout .int8) (.live p.capacity)
    .byteOffset (number q.offset)
  count : Returned ((p.shape (extent c)).layout .int8) (.live p.capacity)
    .length (number q.length)

theorem result {p : Program} {c : Option Nat} {q : Want}
    (positive : 0 < p.offset) (ok : p.check c q = true) : ResultView p c q := by
  obtain ⟨a,len⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,off⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨both,count⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨fits,ready⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨created fits,captured positive c,created ready,?_,of_decide_eq_true count,rfl,
    TypedRABLength.read (of_decide_eq_true off),TypedRABLength.read (of_decide_eq_true len)⟩
  exact TypedSpeciesDefault.produced (src:=source (p.gone c)) (args:=p.args c)
    (dst:={p.target c with id:=resultId}) (choose false).1
    ⟨⟨q.length,of_decide_eq_true count,Nat.zero_le _⟩,rfl⟩ id

theorem ResultView.project {p : Program} {c : Option Nat} {q : Want}
    (h : ResultView p c q) : q.length = (extent c).getD (p.capacity - p.offset) := by
  have got := h.internal
  unfold Program.target TypedArrayStates.Layout.record at got
  have good : ((p.shape (extent c)).layout .int8).view.Fits p.capacity := by
    cases ok : (p.target c).outOfBounds with
    | false => exact TypedArrays.live_iff.mp ok
    | true =>
      have bad := h.internal
      rw [(TypedArrays.out_of_bounds ok).1] at bad
      cases bad
  rw [TypedArrays.live_length good] at got
  have count : q.length = (extent c).getD ((p.capacity-p.offset)/1) :=
    (Option.some.inj got).symm
  rw [Nat.div_one] at count
  exact count

end JsProof.Test262.TypedRABOffset
