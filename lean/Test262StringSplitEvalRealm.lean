import Test262StringSplitEvalLiteral
import Test262RegExpSplitCollect

/-! The string receiver resolves String.prototype.split before the
separator selects its own protocol. The species clone retains the
original bytes and forced sticky flag. Match compilation decodes the
solidus escape only after the literal or original-source read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

def splitId := RegExpSplitRealm.initial.nodes.length

def initial : World :=
  let h := RegExpSplitRealm.initial
  let o := ((h.node 13).getD {}).put StringSplit.splitKey (BoxedBrand.link splitId)
  ((h.setNode 13 o).allocate (StringScripts.proto RegExpIterator.functionPrototype)).2

theorem lookup (s : Text) : StringEdition.Listed .split ∧
    StringSplit.Lookup initial StringSplit.splitKey (.object splitId) (text s) initial :=
  ⟨StringEdition.listed _,StringSplit.looked rfl⟩

def path (i : ObjectId) : Lookup :=
  ⟨i,RegExpProtocol.Kind.split.key,.object RegExpProtocol.Kind.split.index⟩

theorem symbol : RegExpProtocol.Kind.split.key = StringSplit.symbolKey := rfl

def invoke (s input : Text) (lim : Datum) : Option (ObjectId × World) := do
  if valid input then
    let p ← normalize input
    let (_,rx,u) ← createRx ⟨initial,{}⟩ (source p)
    if (path rx).check u.heap then
      let q ← clone (source p)
      if q.rule.sticky then
        let (j,h) ← RegExpSplitCollect.run (ops u.scope (source input) q) u.heap rx s (.primitive lim)
        let _ ← h.node j
        return (j,h)
      else none
    else none
  else none

def Invoked (s input : Text) (lim : Datum) (i : ObjectId) (h : World) :=
  Admitted input ∧
  StringSplit.Lookup initial StringSplit.splitKey (.object splitId) (text s) initial ∧
  ∃ p literal rx u q, Decodes input p ∧ Entered ⟨initial,{}⟩ (source p) literal rx u ∧
    (path rx).Read u.heap ∧
    (StringSplit.request (text s) (.object rx) lim).actuals = [text s,.primitive lim] ∧
    clone (source p) = some q ∧ q.rule.sticky = true ∧
    RegExpModifier.Decoded ⟨p,some (RegExpSymbolSplit.flags (source input))⟩ q ∧
    RegExpSplitCollect.Trace (ops u.scope (source input) q) u.heap rx s (.primitive lim) i h ∧
    RegExpSplit.Applied (ops u.scope (source input) q) u.heap (.object rx) (text s) (.primitive lim)
      (.normal (.object i),h) ∧ RegExpArrayResult.Classified 1 i h

theorem invoked (ok : invoke s input lim = some (i,h)) : Invoked s input lim i h := by
  unfold invoke at ok
  split at ok
  next allowed =>
    obtain ⟨p,raw,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨literal,rx,u⟩,made,more⟩ := Assign.bind_some_iff.mp rest
    dsimp only at more
    split at more
    next via =>
      obtain ⟨q,built,tail⟩ := Assign.bind_some_iff.mp more
      split at tail
      next sticky =>
        obtain ⟨⟨j,t⟩,ran,found⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨_,node,last⟩ := Assign.bind_some_iff.mp found
        cases last
        have ⟨trace,call⟩ := RegExpSplitCollect.executed ran
        exact ⟨admitted allowed,(lookup s).2,p,literal,rx,u,q,decoded raw,entered made,
          Lookup.read via,rfl,built,sticky,RegExpModifier.decoded built,trace,call,
          RegExpSplit.classified call node⟩
      next => cases tail
    next => cases more
  next => cases ok

end JsProof.Test262.StringSplitEval
