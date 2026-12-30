import Test262RegExpSymbolCallHeader
import Test262RegExpSubstitutionRun

/-! The result is computed without consulting any assertion. Successful
array-valued match calls must carry the allocation witness. A miss is
confirmed by the ordinary @@match call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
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
open RegExpCursor (Context)
open RegExpItems (driver)
open RegExpArrayResult (Origin)
open RegExpTemplate (text)

def matching (c : Context) (f : Text) (h : World) (s : Text) :
    Option (Objects.Value × World) := do
  let d := driver c f
  match RegExpArrayResult.run d h c.id (text s) with
  | some (arr,t) => some (.object arr,t)
  | none =>
    let (.normal (.primitive .null),t) ←
      Objects.RegExpMatches.run d.ops h (.object c.id) (text s) | none
    return (.primitive .null,t)

inductive Matched (c : Context) (f : Text) (h : World) (s : Text) :
    Objects.Value → World → Prop where
  | hit : Objects.RegExpMatches.Executed (driver c f).ops h (.object c.id) (text s)
      (.normal (.object arr),t) → Origin 1 arr t → Matched c f h s (.object arr) t
  | miss : Objects.RegExpMatches.Executed (driver c f).ops h (.object c.id) (text s)
      (.normal (.primitive .null),t) → Matched c f h s (.primitive .null) t

theorem matched (ok : matching c f h s = some (v,t)) : Matched c f h s v t := by
  unfold matching at ok
  dsimp only at ok
  split at ok
  next arr u hit =>
    cases ok
    obtain ⟨call,made⟩ := RegExpArrayResult.success hit
    exact .hit call made
  next =>
    obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next _ eq => cases eq;cases rest;exact .miss (Objects.RegExpMatches.run_iff.mp call)
    next => cases rest

inductive Input where
  | search (subject : Text)
  | find (subject : Text)
  | replace (subject template : Text)
  deriving Lean.ToExpr

def Input.kind : Input → RegExpProtocol.Kind
  | .search .. => .search
  | .find .. => .matches
  | .replace .. => .replace

def invoke (c : Context) (f : Text) (h : World) : Input → Option (Objects.Value × World)
  | .search s => do
    let (.normal (.primitive (.number n)),t) ←
      Objects.RegExpQuery.run (driver c f).ops.exec h (.object c.id) (text s) | none
    return (.primitive (.number n),t)
  | .find s => matching c f h s
  | .replace s r => do
    let (.normal (.primitive (.text out)),t) ←
      RegExpSubstitution.applyCall (driver c f).ops h (.object c.id) (text s) (text r) | none
    return (text out,t)

inductive Invoked (c : Context) (f : Text) (h : World) :
    Input → Objects.Value → World → Prop where
  | search : Objects.RegExpQuery.Executed (driver c f).ops.exec h (.object c.id) (text s)
      (.normal (.primitive (.number n)),t) → Invoked c f h (.search s) (.primitive (.number n)) t
  | find : Matched c f h s v t → Invoked c f h (.find s) v t
  | replace : RegExpSubstitution.Applied (driver c f).ops h (.object c.id) (text s) (text r)
      (.normal (text out),t) → Invoked c f h (.replace s r) (text out) t

theorem invoked (ok : invoke c f h x = some (v,t)) : Invoked c f h x v t := by
  cases x with
  | search =>
    obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next _ _ eq => cases eq;cases rest;exact .search (Objects.RegExpQuery.run_iff.mp call)
    next => cases rest
  | find => exact .find (matched ok)
  | replace =>
    obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next _ _ eq => cases eq;cases rest;exact .replace (RegExpSubstitution.applied_iff.mp call)
    next => cases rest

theorem arrayOrigin (call : Invoked c f h x (.object arr) t) : Origin 1 arr t := by
  cases call with
  | find result => cases result with
    | hit _ origin => exact origin

end JsProof.Test262.RegExpSymbolCall
