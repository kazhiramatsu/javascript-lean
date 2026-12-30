import Test262StringSplitSequenceParts
import Test262RegExpNumberSplitBlock

/-! Expose the exact loop after @@split retrieval, SpeciesConstructor,
flag computation, sticky matcher construction and limit conversion.
Keep the ordinary single-step definition authoritative. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
open RegExpNumberSplit (Session)
open RegExpTextSeparator (make library request splitId)
open RegExpSplit.Entry (launch Check conclude)
open Strings.Protocol (getV)

def startSession (h : World) (r : Row) : Option Session := do
  let t ← RegExpTextSeparator.lookup h r.value
  let (p,i,u) ← make r.input t
  let (.normal f,y) ← getV (library u.scope r.input p) u.heap (request r.value i r.bound) | none
  if f = .object splitId then
    let engine := RegExpTextSeparator.ops u.scope r.input p
    let a ← launch engine y i r.value r.bound
    return ⟨engine,a⟩
  else none

def finish (x : Session) (r : Row) (c : Check State) : Option World := do
  let (.normal (.object array),h) ← conclude x.engine x.input c | none
  if (h.node array).isSome then checkArray h array r.expected else none

theorem linked (ok : startSession h r = some x) : step h r = finish x r x.first := by
  obtain ⟨t,read,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,created,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,symbol,invoke⟩ := Assign.bind_some_iff.mp next
  split at invoke
  next f y =>
    split at invoke
    next yes =>
      subst f
      obtain ⟨a,ready,hit⟩ := Assign.bind_some_iff.mp invoke
      cases hit
      rw [step,read]
      dsimp only [Bind.bind,Option.bind]
      rw [created]
      dsimp only [Option.bind]
      rw [RegExpTextSeparator.split,ite_eq_right (by intro bad;cases bad)]
      rw [symbol]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left rfl,RegExpSplit.Entry.started ready]
      unfold finish Session.first
      dsimp only
      cases conclude (RegExpTextSeparator.ops u.scope r.input p) a (RegExpSplit.Entry.initial a) with
      | none => rfl
      | some pair =>
        obtain ⟨value,w⟩ := pair
        cases value with
        | typeError | throwValue => rfl
        | normal v =>
          cases v with
          | primitive | symbol => rfl
          | object array =>
            dsimp only [Bind.bind,Option.bind]
            cases (w.node array).isSome <;> rfl
    next => cases invoke
  next => cases invoke

theorem resumed {x : Session} (hit : PostTest.Piece.chunk x.step k f = some g)
    (r : Row) : finish x r f = finish x r g := by
  unfold finish conclude
  unfold Session.step at hit
  rw [PostTest.Piece.resume hit]

end JsProof.Test262.StringSplitSequence
