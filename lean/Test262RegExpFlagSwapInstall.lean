import Test262RegExpReplaceCompile
import Test262RegExpExecRealm
import ObjectRegExpReplaceCursor

/-! Replace one inherited RegExp flag getter by defining its real
accessor. The descriptor and the getter have fresh, separate identities.
No exec write occurs during the definition. -/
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

structure Accessor where
  flag : Flag
  id : ObjectId

def Accessor.found (a : Accessor) : Found :=
  ⟨StringFlags.prototype,.accessor (some a.id) none false true⟩

def descriptor (h : World) :=
  let (i,u) := h.allocate (proto 0)
  let (f,v) := u.allocate fnObject
  let o := (proto 0).put (key "get") (.fresh (.object f))
  (i,f,v.setNode i o)

def hooks (f : ObjectId) : Objects.Properties.Hooks State :=
  ⟨StringScripts.getter,fun _ j => decide (f = j)⟩

def define (h : World) (flag : Flag) : Option (Accessor × World) := do
  if resolve h RegExpRecompile.definePath then
    let u ← prototype h
    let (i,f,v) := descriptor u
    let (.normal (.object j),t) ← Objects.Properties.defineProperty .object (hooks f)
      v 3 (.object StringFlags.prototype) flag.key (.object i) | none
    if j = StringFlags.prototype then return (⟨flag,f⟩,t) else none
  else none

def Defined (h : World) (flag : Flag) (a : Accessor) (t : World) :=
  Resolved h RegExpRecompile.definePath ∧ a.flag = flag ∧ ∃ u i v, Prototype h u ∧
    descriptor u = (i,a.id,v) ∧ u.node i = none ∧ (u.allocate (proto 0)).2.node a.id = none ∧
    Objects.Properties.defineProperty .object (hooks a.id) v 3 (.object StringFlags.prototype)
      flag.key (.object i) = some (.normal (.object StringFlags.prototype),t)

theorem defined (ok : define h flag = some (a,t)) : Defined h flag a t := by
  unfold define at ok
  split at ok
  next path =>
    obtain ⟨u,recv,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,put,done⟩ := Assign.bind_some_iff.mp tail
    split at done
    next j eq =>
      split at done
      next same =>
        cases done
        subst j
        exact ⟨resolved path,rfl,u,_,_,prototype_read recv,rfl,u.allocate_fresh (proto 0),
          (u.allocate (proto 0)).2.allocate_fresh fnObject,put⟩
      next => cases done
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpFlagSwap
