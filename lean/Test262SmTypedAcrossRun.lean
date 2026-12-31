import Test262SmTypedAcrossPublish

/-!
For each source constructor and destination constructor, derive the concrete buffer reads, same-realm copy, publication, foreign result and preservation. Every admitted memory history can be used for the subsequent pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedClone (Accepted Payload Each Holds record)
open TypedArrays.Copy (plan Route)

structure Donor (p : Program) (a : Ctor) : Prop where
  input : SmTypedInput.Prepared a.element p.input p.input
  outcome : Returned a p.input donorTag (record a.element p.input)
  memory : ∀ le, ∃ log,
    TypedColumn.Built false p.input p.input a.element .passthrough le log ∧
    DataViews.Admits DataViews.Update.word log ∧ ∀ pick, DataViews.Admits pick log →
      ∃ t, Result (record a.element p.input) (source a p.input) a.shared p.input le
        (DataViews.replay pick log) t

theorem donor {p a} (ok : Checked p) (mem : a ∈ roster .any) : Donor p a := by
  have data := ok.accepted.prepared (SmTypedClone.numeric mem).1
  obtain ⟨_,built⟩ := data.writes false
  have out := returned ok.accepted mem (ok.each mem).1 built.size rfl
    (show TypedArrayStates.bufferId ≠ donorTag+1 by decide)
  refine ⟨data,out,?_⟩
  intro le
  obtain ⟨log,bytes,adm,all⟩ := SmTypedClone.reads data le
  exact ⟨log,bytes,adm,fun choose allowed => out.bytes _ _ (all choose allowed)⟩

structure Matched (p : Program) (a b : Ctor) : Prop where
  initialized : Initialized b.element (.copy (source a p.input)) (geometry p.input.length)
  created : Route.reply b.element temporary (plan (source a p.input) b.element) =
    .normal (base b p.input)
  wrapped : Returned b p.input sharedTag (base b p.input)
  localWidth : Width b.element p.input.length b.shared
  exposed : Published (source a p.input)
  throughName : TypedArrayIndexRealm.Bound b.element
  compiled : peerEval p a b
  result : Route.reply b.element remote (plan (source a p.input) b.element) =
    .normal (peer b p.input)
  peerLength : (peer b p.input).length = some p.input.length
  plain : Width b.element p.input.length false
  actual : ∀ le h, Holds (source a p.input) le h 0 p.input →
    ∃ temp built t, Pair a b p.input le h temp built t

theorem matched {p a b} (ok : Checked p) (left : a ∈ roster .any) (right : b ∈ roster .any) :
    Matched p a b := by
  have h := (donor ok left).outcome
  have same : big (source a p.input).view.element = big b.element := by
    change big (finishAs a p.input.length donorTag (record a.element p.input)).view.element = _
    rw [h.element,(SmTypedClone.numeric left).2,(SmTypedClone.numeric right).2]
  have init : Initialized b.element (.copy (source a p.input)) (geometry p.input.length) :=
    .copied h.size same
  obtain ⟨first,firstLen⟩ := TypedArrays.Copy.returned init temporary
  obtain ⟨last,lastLen⟩ := TypedArrays.Copy.returned init remote
  have fit := (ok.each right).1
  have wrap := returned ok.accepted right fit firstLen rfl
    (show temporary+1 ≠ sharedTag+1 by decide)
  exact ⟨init,first,wrap,wrap.seen,published _,(lookup b).1,script_done ok right init,
    last,lastLen,width fit false,fun _ _ cells =>
      pair init (ok.accepted.every _ (SmTypedClone.numeric right).1).lane wrap cells⟩

theorem Matched.shared {p a b} (out : Matched p a b) (shared : b.shared = true) :
    Attached b.element p.input.length sharedTag ∧
    b.id ≠ b.base.id ∧
    Buffers.inspect (.byteLength true) (some (block false (p.input.length*b.element.bytes))) =
      .typeError :=
  ⟨out.wrapped.shared shared,(lookup b).2.2.2 shared,out.plain.2.2.2.1⟩

theorem Matched.sameValue {p a b} (out : Matched p a b) :
    let expected := Compound.ArithmeticNumber.product (.ofNat p.input.length)
      (.ofNat b.element.bytes)
    let count := p.input.length*b.element.bytes
    expected = some (.ofNat count) ∧
    Buffers.inspect (.byteLength b.shared) (some (block b.shared count)) =
      .normal (Buffers.sizeValue count) ∧
    Buffers.inspect (.byteLength false) (some (block false count)) =
      .normal (Buffers.sizeValue count) :=
  ⟨out.plain.2.2.2.2,out.localWidth.2.2.1,out.plain.2.2.1⟩

end JsProof.Test262.SmTypedAcross
