import Test262RegExpForcedIndexRealm

/-! An overridden exec uses one captured mutable boolean. The false
branch stores the coercible object before changing the binding. The
other branch returns null with no further write. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)
open RegExpClosures (localVar write)
open StringScripts (getter)
open RegExpExecArguments (Saw read saw)

abbrev Reply := Outcome State Objects.Value

def callback (x : Scene) (h : World) : Option Reply := do
  let .primitive (.flag used) ← localVar h latch | none
  if used then return (.normal (.primitive .null),h)
  let u ← assign h x.rx.id lastKey (.object x.boxId)
  return (.normal (.object x.matchId),write u latch (flag true))

inductive Callback (x : Scene) (h : World) : Reply → Prop where
  | seen : localVar h latch = some (flag true) →
      Callback x h (.normal (.primitive .null),h)
  | first : localVar h latch = some (flag false) →
      Objects.Set getter h x.rx.id lastKey (.object x.boxId) (.object x.rx.id)
        3 (.normal true,u) →
      localVar (write u latch (flag true)) latch = some (flag true) →
      Callback x h (.normal (.object x.matchId),write u latch (flag true))

theorem called (ok : callback x h = some out) : Callback x h out := by
  obtain ⟨v,found,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d with
    | flag b =>
      cases b with
      | true => cases more; exact .seen found
      | false =>
        change (assign h x.rx.id lastKey (.object x.boxId)).bind _ = _ at more
        obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp more
        cases done
        exact .first found (assigned hit) (RegExpClosures.read_back _ _ _)
    | _ => cases more
  | _ => cases more

def invoke (x : Scene) (z : Number) (h : World) (fn self : Objects.Value)
    (args : List Objects.Value) : Option Reply :=
  if fn = .object x.execId ∧ self = .object x.rx.id then callback x h
  else if (fn = .object x.converter ∧ self = .object x.boxId ∧ args = []) ∧
      resolve h path = true then some (.normal (.primitive (.number z)),h)
  else none

inductive Invoked (x : Scene) (z : Number) (h : World) :
    Objects.Value → Objects.Value → List Objects.Value → Reply → Prop where
  | exec : Callback x h out →
      Invoked x z h (.object x.execId) (.object x.rx.id) args out
  | convert : Resolved h path →
      Invoked x z h (.object x.converter) (.object x.boxId) []
        (.normal (.primitive (.number z)),h)

theorem invoked (ok : invoke x z h fn self args = some out) :
    Invoked x z h fn self args out := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨rfl,rfl⟩ := yes
    exact .exec (called ok)
  next =>
    split at ok
    next yes =>
      obtain ⟨⟨rfl,rfl,rfl⟩,refs⟩ := yes
      cases ok
      exact .convert (resolved refs)
    next => cases ok

end JsProof.Test262.RegExpForcedIndex
