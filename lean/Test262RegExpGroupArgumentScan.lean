import Test262RegExpGroupArgumentRender

/-! A complete global scan precedes the unique callback. Reconnect
the explicit scan and render phases to the ordinary replacement rule. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpReplace (Scanned)
open Objects.RegExpMatches (request)

def once (x : Frame) (target : String) (fn : ObjectId) (s : Text)
    (h : World) : Option (Text × World) := do
  guard (Strings.allowed s)
  let a := installed x target fn
  let (.normal (.primitive (.text [103])),u) ← RegExpFlags.access a.exec.getter a.flagsGetter
    a.exec.fuel h x.id Strings.Protocol.flags | none
  let (.normal [i],w) ← RegExpReplace.scan a.exec (request x.id s [103]) (a.budget s) u | none
  renderOne x target fn s i w

def Visited (x : Frame) (target : String) (fn : ObjectId) (s : Text)
    (h : World) (out : Text) (t : World) :=
  let a := installed x target fn
  ∃ u i w, RegExpFlags.Accessed a.exec.getter a.flagsGetter a.exec.fuel h x.id
    Strings.Protocol.flags (.normal (text [103]),u) ∧
    Scanned a.exec (request x.id s [103]) (a.budget s) u (.normal [i],w) ∧
    Processed x target fn s i w out t

theorem visited (ok : once x target fn s h = some (out,t)) :
    Visited x target fn s h out t ∧
    RegExpSubstitution.Applied (installed x target fn) h (.object x.id) (text s) (.object fn)
      (.normal (text out),t) := by
  obtain ⟨_,allowed,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,flags,c⟩ := Assign.bind_some_iff.mp b
  split at c
  next u =>
    obtain ⟨_,scanned,tail⟩ := Assign.bind_some_iff.mp c
    split at tail
    next i w =>
      obtain ⟨visit,done⟩ := processed tail
      have scan := RegExpReplace.scan_iff.mp scanned
      have read := RegExpFlags.access_iff.mp flags
      let a := installed x target fn
      have fnOk : RegExpReplace.callable a h (.object fn) = true :=
        (RegExpCallback.dispatch (library x) fn (body target) h .undef []).1
      have ready : RegExpReplace.Prepared a h (.object fn) (.normal (.function (.object fn)),h) :=
        RegExpReplace.prepare_iff.mp (by rw [RegExpReplace.prepare,ite_eq_left fnOk])
      have subject := RegExpReset.text (GeneratorMeta.guarded allowed) a h
      have f := RegExpReset.text (s := [103]) rfl a u
      refine ⟨⟨u,i,w,read,scan,visit⟩,.normal subject (.normal ready
        (.normal read (.normal f (.normal scan ?_))))⟩
      rw [RegExpReplace.Finished]
      exact .normal (RegExpReplace.render_iff.mpr done) rfl
    next => cases tail
  next => cases c

end JsProof.Test262.RegExpGroupArgument
