import Test262RegExpCursorStoreSlot

/-! The hook participates in OrdinaryToPrimitive only through the
general conversion interface. A call must have the original receiver
and zero arguments. It writes the captured flag before returning. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpCursorStore
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open IntrinsicOwn (getOwnDescriptor Fresh)
open RegExpSymbolCall (initial binding)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpSyntax (Literal)
open RegExpArrayResult (Origin Classified)

def callable (f : Frame) (h : World) (v : Objects.Value) :=
  decide (v = .object f.closure) || StringScripts.callable h v

def call (p : Header) (f : Frame) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if fn = .object f.closure then
    if recv = .object f.receiver ∧ args = [] then
      let t ← place h p.flag (flagValue p.update)
      return (.normal (number p.returned),t)
    else none
  else StringScripts.call h fn recv args

def ops (p : Header) (f : Frame) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with strings.conversion := ⟨StringScripts.lookup,callable f,call p f⟩}

theorem effect (ok : (ops p f).strings.conversion.call h (.object f.closure) recv args =
    some out) : recv = .object f.receiver ∧ args = [] ∧
    ∃ t, Placed h p.flag (flagValue p.update) t ∧ out = (.normal (number p.returned),t) := by
  change call p f h (.object f.closure) recv args = some out at ok
  rw [call,ite_eq_left rfl] at ok
  split at ok
  next hit =>
    obtain ⟨t,step,last⟩ := Assign.bind_some_iff.mp ok
    exact ⟨hit.1,hit.2,t,placed step,(Option.some.inj last).symm⟩
  next => cases ok

def method (p : Header) (f : Frame) := [base p f,Method.exec.lookup f.rx.id]

def invoke (p : Header) (f : Frame) (s : Text) (h : World) : Option (ObjectId × World) := do
  if f.rx.code.stateful && Strings.allowed s && resolve h (method p f) then
    let (.normal (some j),t) ← RegExpCore.exec (ops p f) f.rx.slots h (.object f.rx.id)
      (.primitive (.text s)) | none
    return (j,t)
  else none

def Invoked (p : Header) (f : Frame) (s : Text) (h : World) (j : ObjectId) (t : World) :=
  f.rx.code.stateful = true ∧ Resolved h (method p f) ∧
    Strings.Coerced (ops p f).strings h (.primitive (.text s)) .string
      (ops p f).strings.codec.asText (.normal s,h) ∧
    RegExpCore.Executed (ops p f) f.rx.code h f.rx.id s (.normal (some j),t) ∧
    Origin 1 j t

theorem invoked (ok : invoke p f s h = some (j,t)) : Invoked p f s h j t := by
  unfold invoke at ok
  split at ok
  next ready =>
    obtain ⟨a,m⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨flag,length⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨_,run,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next =>
      cases done
      cases (RegExpCore.exec_iff f.rx.branded).mp run with
      | normal cast traced =>
        have castEq := (Strings.Composition.as_text (Strings.allowed_iff.mp length)
          (ops p f).strings h).symm.trans (Strings.coerce_iff.mpr cast)
        cases Option.some.inj castEq
        exact ⟨flag,resolved m,cast,traced,RegExpArrayResult.captured traced⟩
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpCursorStore
