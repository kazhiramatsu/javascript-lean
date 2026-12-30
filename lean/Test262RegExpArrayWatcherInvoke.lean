import Test262RegExpArrayWatcherInstall
import Test262StringNormalArgument

/-! Resolve the String method before evaluating the literal. The built-in
global matcher creates its own data properties from the compiled dot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

def invoke (h : World) (s : Text) : Option (ObjectId × World) := do
  let u ← StringNormalArgument.method Method.matching.site h (text s)
  let (x,v) ← RegExpTemplate.create true [46] [103] u
  let w ← fetch x s .matching v
  let (.normal (.object i),t) ← Objects.RegExpMatches.run (library x) w (.object x.id) (text s)
    | none
  return (i,t)

def Matched (h : World) (s : Text) (i : ObjectId) (t : World) :=
  ∃ u x v w, StringMethodLoan.Resolved Method.matching.site h (text s) u ∧
    RegExpTemplate.Created true [46] [103] u x v ∧
    FoundHook x s .matching v w ∧
    Objects.RegExpMatches.Executed (library x) w (.object x.id) (text s) (.normal (.object i),t) ∧
    Strings.Protocol.Executed .es2025 (protocol x) (Method.matching.request s x.id) v
      (.normal (some (.object i)),t)

theorem matched (ok : invoke h s = some (i,t)) : Matched h s i t := by
  obtain ⟨u,methodOk,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,v⟩,created,b⟩ := Assign.bind_some_iff.mp a
  obtain ⟨w,hook,c⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp c
  split at done
  next =>
    cases done
    exact ⟨u,x,v,w,StringNormalArgument.found methodOk,RegExpTemplate.created created,
      fetched hook,Objects.RegExpMatches.run_iff.mp ran,
      .normal (fetched hook) (.called (out := (.normal (.object i),t)) rfl rfl ran)⟩
  next => cases done

end JsProof.Test262.RegExpArrayWatcher
