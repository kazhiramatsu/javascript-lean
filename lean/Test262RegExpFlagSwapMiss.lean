import Test262RegExpFlagSwapFlags

/-! A fresh arrow is visible through inherited exec lookup after the
flags getter and any strict lastIndex reset. Its null result ends
collection and therefore renders the unchanged subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagSwap
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open RegExpLiveCursor (cast_text)
open Objects.RegExpMatches (request)
open RegExpReplace (resetBefore entered Missed Prepared)

def replacement (c : Context) : Found :=
  ⟨StringFlags.prototype,.data (.object c.arrow) true false true⟩

def lookup (c : Context) (h : World) :=
  decide (search h c.receiver.id execKey (library c).exec.fuel = some (some (replacement c)))

theorem found (ok : lookup c h = true) :
    RegExpExec.Read (library c).exec h c.receiver.id execKey (.normal (.object c.arrow),h) := by
  have good := of_decide_eq_true ok
  apply RegExpExec.read_iff.mp
  rw [RegExpExec.get,Objects.get,good]
  rfl

theorem dispatched (ok : lookup c h = true) (s : Text) :
    RegExpExec.Executes (library c).exec h c.receiver.id s (.normal none,h) := by
  obtain ⟨callable,call⟩ := dispatch c h s
  exact .normal (found ok) (.user callable (.normal call rfl))

theorem prepared (c : Context) (h : World) (ok : Text.Representable r) :
    Prepared (library c) h (text r) (.normal (.template r),h) := by
  have plain : RegExpReplace.callable (library c) h (text r) = false := rfl
  rw [Prepared,plain,ite_eq_right (by decide)]
  exact .normal (cast_text ok) rfl

def replace (c : Context) (s r : Text) (h : World) : Option World := do
  if (RegExpCursor.Method.exec.lookup c.receiver.id).check h && Strings.allowed s &&
      Strings.allowed r then
    let (f,u) ← flags c h
    if Strings.allowed f && decide (c.arrow ≠ builtinExec) then
      let t ← resetBefore (library c).exec (request c.receiver.id s f) u
      if lookup c t then some t else none
    else none
  else none

structure Finished (c : Context) (s r : Text) (h t : World) : Prop where
  original : (RegExpCursor.Method.exec.lookup c.receiver.id).Read h
  distinct : c.arrow ≠ builtinExec
  effects : ∃ f u, ReadFlags c h f u ∧
    Missed (library c).exec (request c.receiver.id s f) u t
  inherited : RegExpExec.Read (library c).exec t c.receiver.id execKey
    (.normal (.object c.arrow),t)
  called : RegExpExec.call (library c).exec c.receiver.id s (.object c.arrow) t =
    some (.normal (.primitive .null),t)
  rendered : Applied (library c) h (.object c.receiver.id) (text s) (text r)
    (.normal (text s),t)

theorem finished (ok : replace c s r h = some t) : Finished c s r h t := by
  unfold replace at ok
  split at ok
  next pre =>
    obtain ⟨both,sub⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨previous,subject⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨⟨f,u⟩,read,tail⟩ := Assign.bind_some_iff.mp ok
    dsimp only at tail
    split at tail
    next good =>
      obtain ⟨valid,apart⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨_,reset,done⟩ := Assign.bind_some_iff.mp tail
      split at done
      next nextFn =>
        cases done
        have seen := read_flags read
        have miss : Missed (library c).exec (request c.receiver.id s f) u t :=
          ⟨t,entered reset,dispatched nextFn s⟩
        refine ⟨Lookup.read previous,of_decide_eq_true apart,⟨f,u,seen,miss⟩,found nextFn,
          (dispatch c t s).2,?_⟩
        exact .normal (cast_text (Strings.allowed_iff.mp subject))
          (.normal (prepared c h (Strings.allowed_iff.mp sub))
          (.normal seen.access (.normal (cast_text (Strings.allowed_iff.mp valid))
            (.normal (miss.scanned (s.length + 1)) rfl))))
      next => cases done
    next => cases tail
  next => cases ok

end JsProof.Test262.RegExpFlagSwap
