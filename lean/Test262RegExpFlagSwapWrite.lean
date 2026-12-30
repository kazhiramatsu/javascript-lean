import Test262RegExpFlagSwapInstall

/-! The getter evaluates the RegExp.prototype base and only then
creates the arrow and writes it to exec. Its normal completion has
value undefined. The arrow independently returns null when called. -/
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

structure Context where
  receiver : Receiver
  getter : Accessor
  arrow : ObjectId

def assign (c : Context) (h : World) : Option World := do
  let u ← prototype h
  let (f,v) := u.allocate fnObject
  if f = c.arrow then put v StringFlags.prototype execKey (.object f) else none

def Assigned (c : Context) (h t : World) :=
  ∃ u v, Prototype h u ∧ u.allocate fnObject = (c.arrow,v) ∧ u.node c.arrow = none ∧
    Objects.Set StringScripts.getter v StringFlags.prototype execKey (.object c.arrow)
      (.object StringFlags.prototype) 3 (.normal true,t)

theorem assigned (ok : assign c h = some t) : Assigned c h t := by
  unfold assign at ok
  obtain ⟨u,recv,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next eq =>
    refine ⟨u,(u.allocate fnObject).2,prototype_read recv,?_,?_,written ?_⟩
    · exact Prod.ext eq rfl
    · rw [← eq]; exact u.allocate_fresh fnObject
    · rw [← eq]; exact tail
  next => cases tail

def getter (c : Context) : Calls State := fun f this args h =>
  if f = c.getter.id then
    if this = .object c.receiver.id ∧ args = [] then
      match assign c h with
      | some t => (.normal .undef,t)
      | none => (.typeError,h)
    else (.typeError,h)
  else StringFlags.getter c.receiver.scope f this args h

theorem replaced (ok : assign c h = some t) :
    getter c c.getter.id (.object c.receiver.id) [] h = (.normal .undef,t) := by
  unfold getter
  rw [ite_eq_left rfl,ite_eq_left (And.intro rfl rfl),ok]

def arrow : Action := fun h _ _ => some (.normal (.primitive .null),h)

def library (c : Context) : Objects.RegExpMatches.Ops State :=
  let ops := RegExpReplaceCompile.library c.receiver
  install {ops with exec.getter := getter c} c.arrow arrow

theorem dispatch (c : Context) (h : World) (s : Text) :
    (library c).exec.strings.conversion.callable h (.object c.arrow) = true ∧
    RegExpExec.call (library c).exec c.receiver.id s (.object c.arrow) h =
      some (.normal (.primitive .null),h) :=
  RegExpCallback.dispatch _ c.arrow arrow h (.object c.receiver.id) [text s]

end JsProof.Test262.RegExpFlagSwap
