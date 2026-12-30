import Test262RegExpSplitDeletedRealm

/-! §22.2.4.1. A branded separator supplies its internal source even
when IsRegExp observed a falsy @@match. Read the constructor's prototype
before applying the failure semantics of RegExpInitialize. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitDeleted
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
open RegExpActions (Prototype prototype prototype_read)
open RegExpTextSeparator (intrinsic)
open StringMatchIterator (ctor)
open RegExpConstructor (raw protoKey)

def attempt (r : StringFlags.Scope) (x : Source) (h : World) (c i : ObjectId)
    (flags : Text) : Option (ObjectId × World) := do
  if c ≠ ctor then none else
  let op := intrinsic r i x
  let (.normal _,t) ← op.strings.isRegExp h (.object i) | none
  let (.normal v,w) ← Objects.get op.getter t op.ctor protoKey (.object op.ctor) op.fuel | none
  if v ≠ .object op.proto then none else
  if (RegExpFault.Input.mk x.pattern (some flags)).failed then
    let (_,u) := w.allocate (raw op.proto)
    return u.allocate (RegExpFault.fault syntaxPrototype)
  else none

def build (r : StringFlags.Scope) (x : Source) : RegExpMatch.Construct :=
  fun h c i f => (attempt r x h c i f).map fun (j,t) => (.throwValue (.object j),t)

def Rejected (r : StringFlags.Scope) (x : Source) (h : World) (c i : ObjectId)
    (f : Text) (j : ObjectId) (t : World) :=
  let op := intrinsic r i x
  c = ctor ∧ ∃ b u w,
    op.strings.isRegExp h (.object i) = some (.normal b,u) ∧
    RegExpConstructor.Selected op i b u (.normal (text x.pattern),u) ∧
    Get op.getter u op.ctor protoKey (.object op.ctor) op.fuel (.normal (.object op.proto),w) ∧
    RegExpFault.Rejected op syntaxPrototype ⟨x.pattern,some f⟩ w j t

theorem rejected (ok : attempt r x h c i f = some (j,t)) :
    Rejected r x h c i f j t ∧ build r x h c i f = some (.throwValue (.object j),t) := by
  refine ⟨?_,by rw [build,ok];rfl⟩
  unfold attempt at ok
  split at ok
  case isTrue => cases ok
  rename_i chosen
  obtain ⟨_,matched,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next b u =>
    obtain ⟨_,fetch,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next v w =>
      split at ok
      case isTrue => cases ok
      rename_i found
      split at ok
      case isFalse => cases ok
      rename_i bad
      rw [Decidable.of_not_not found] at fetch
      cases ok
      exact ⟨Decidable.of_not_not chosen,b,u,w,matched,RegExpTextSeparator.internal r i x b u,
        get_iff.mpr fetch,RegExpFault.prevents bad w (intrinsic r i x) syntaxPrototype⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSplitDeleted
