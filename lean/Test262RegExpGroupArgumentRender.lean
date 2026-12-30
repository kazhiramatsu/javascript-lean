import Test262RegExpGroupArgumentCallback

/-! Require one extracted material with exactly one unnamed capture.
This disallows proving an undefined observation via an empty result list. -/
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
open RegExpReplace (Current Extracted Rendered)

def renderOne (x : Frame) (target : String) (fn : ObjectId) (s : Text) (i : ObjectId)
    (h : World) : Option (Text × World) := do
  let op := (installed x target fn).exec
  let (.normal m,u) ← RegExpReplace.extract op budget s.length i h | none
  let [_] := m.captures | none
  guard (decide (m.groups = .undef))
  let (.normal rep,t) ← functional op s m (.object fn) u | none
  return ((({} : Current).insert s m rep).result s,t)

def Processed (x : Frame) (target : String) (fn : ObjectId) (s : Text) (i : ObjectId)
    (h : World) (out : Text) (t : World) :=
  ∃ m u rep, Extracted (installed x target fn).exec budget s.length i h (.normal m,u) ∧
    Records x target fn s m u rep t ∧ out = (({} : Current).insert s m rep).result s

theorem processed (ok : renderOne x target fn s i h = some (out,t)) :
    Processed x target fn s i h out t ∧
    Rendered (installed x target fn).exec unboxed budget (.function (.object fn)) s [i] {} h
      (.normal out,t) := by
  obtain ⟨_,got,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next m u =>
    split at b
    next part single =>
      obtain ⟨_,plain,c⟩ := Assign.bind_some_iff.mp b
      obtain ⟨_,done,tail⟩ := Assign.bind_some_iff.mp c
      split at tail
      next rep v =>
        cases tail
        have read := RegExpReplace.extract_iff.mp got
        refine ⟨⟨m,u,_,read,records single (of_decide_eq_true (GeneratorMeta.guarded plain)) done,rfl⟩,?_⟩
        rw [Rendered]
        exact .normal (.normal read (.normal (RegExpReplace.functional_iff.mp done) rfl)) rfl
      next => cases tail
    next => cases b
  next => cases b

end JsProof.Test262.RegExpGroupArgument
