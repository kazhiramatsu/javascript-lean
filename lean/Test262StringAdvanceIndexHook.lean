import Test262StringAdvanceIndexRealm

/-! Check the retrieved symbol method, receiver and actual argument list before entering a builtin. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

def dispatch (x : Frame) (m : Method) (s : Text) (h : World) (f receiver : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if f = .object m.kind.index ∧ receiver = .object x.id ∧ args = (m.args s x.id).actuals then
    evaluate x m h (text s)
  else none

def libraryOp (x : Frame) (m : Method) (s : Text) : Protocol.Ops State :=
  {StringFlags.ops x.scope with
    strings.conversion.callable := fun h f =>
      decide (f = .object m.kind.index) || StringFlags.callable h f
    strings.conversion.call := dispatch x m s}

def fetch (x : Frame) (m : Method) (s : Text) (h : World) : Option World :=
  match Protocol.getV (libraryOp x m s) h (m.args s x.id) with
  | some (.normal (.object f),t) => if m.kind.index = f then some t else none
  | _ => none

def Fetched (x : Frame) (m : Method) (s : Text) (h t : World) :=
  Protocol.getV (libraryOp x m s) h (m.args s x.id) =
    some (.normal (.object m.kind.index),t)

theorem fetched (ok : fetch x m s h = some t) : Fetched x m s h t := by
  unfold fetch at ok
  split at ok
  next f u read =>
    split at ok
    next same =>
      subst f
      cases ok
      exact read
    next => cases ok
  next => cases ok

theorem delivered (answer : Evaluated x m h (text s) out) :
    Protocol.Invoked (libraryOp x m s) (m.args s x.id) (.object m.kind.index) h
      (out.map some) := by
  refine .called rfl ?_ ?_
  · change (decide (Objects.Value.object m.kind.index = .object m.kind.index) || _) = true
    rw [decide_eq_true (Eq.refl _)]
    rfl
  · change dispatch x m s h (.object m.kind.index) (.object x.id) (m.args s x.id).actuals = _
    rw [dispatch,ite_eq_left ⟨rfl,rfl,rfl⟩]
    exact evaluate_iff.mpr answer

end JsProof.Test262.StringAdvanceIndex
