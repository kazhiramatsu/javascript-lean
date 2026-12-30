import Test262RegExpTextSeparatorCall
import Test262RegExpLiveCursorMatch

/-! A reusable cut through RegExp.prototype[@@split] for successful
calls on objects with string flags. Retain the intermediate heap
before and after species construction for observable user code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitCollect
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpSplit (Ops Applied Collected sticky)
open RegExpFlags (access Accessed access_iff)

def run (a : Ops State) (h : World) (i : ObjectId) (s : Text) (lim : Objects.Value) :
    Option (ObjectId × World) := do
  let r := a.realm
  let (.normal c,t) ← SpeciesConstructor.run r.species h i | none
  let (.normal (.primitive (.text fs)),u) ← access r.species.getter r.flagsGetter
    r.species.fuel t i Strings.Protocol.flags | none
  let (.normal m,v) ← r.construct u c i (sticky fs) | none
  if Strings.allowed s && Strings.allowed fs then
    let (.normal (.object j),w) ← RegExpSplit.collect a s fs lim m v | none
    return (j,w)
  else none

def Trace (a : Ops State) (h : World) (i : ObjectId) (s : Text)
    (lim : Objects.Value) (j : ObjectId) (w : World) :=
  let r := a.realm
  ∃ c t fs u m v, SpeciesConstructor.Selected r.species h i (.normal c,t) ∧
    Accessed r.species.getter r.flagsGetter r.species.fuel t i Strings.Protocol.flags
      (.normal (text fs),u) ∧
    r.construct u c i (sticky fs) = some (.normal m,v) ∧
    Collected a s fs lim m v (.normal (.object j),w)

theorem executed (ok : run a h i s lim = some (j,w)) :
    Trace a h i s lim j w ∧ Applied a h (.object i) (text s) lim (.normal (.object j),w) := by
  unfold run at ok
  obtain ⟨_,chosen,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  obtain ⟨_,build,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  split at ok
  next valid =>
    obtain ⟨_,finish,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next =>
      cases ok
      obtain ⟨small,allowed⟩ := Bool.and_eq_true_iff.mp valid
      have ctor := SpeciesConstructor.run_iff.mp chosen
      have flags := access_iff.mp read
      have done := RegExpSplit.collect_iff.mp finish
      exact ⟨⟨_,_,_,_,_,_,ctor,flags,build,done⟩,
        .normal (cast_text (Strings.allowed_iff.mp small)) (.normal ctor (.normal flags
          (.normal (cast_text (Strings.allowed_iff.mp allowed)) (.normal build done))))⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSplitCollect
