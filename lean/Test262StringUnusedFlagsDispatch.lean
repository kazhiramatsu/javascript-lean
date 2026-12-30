import Test262StringUnusedFlagsIntrinsic

/-! Replacing a plain string uses Replace once. A suffix of additional
literal argument expressions has no effect on the dispatch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringUnusedFlags
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)
open RegExpTemplate (Frame library)
open StringProtocolOverride (site missing)

def invoke (s : Text) (h : World) : Input → Option (Objects.Value × World)
  | .regex b q => regex b s q h
  | .replace q r => do
    let t ← Replacement.dispatch .es2025 StringSplit.dispatch
      (StringNormalArgument.request s q r) h
    let .normal v := t.result | none
    return (text v,t.heap)

def Invoked (s : Text) (h : World) (a : Input) (v : Objects.Value) (t : World) :=
  match a with
  | .regex b q => Matched b s q h v t
  | .replace q r =>
    ∃ trace result, Replacement.Dispatched .es2025 StringSplit.dispatch
      (StringNormalArgument.request s q r) h trace ∧ trace.result = Objects.Completion.normal result ∧
      v = text result ∧ t = trace.heap

theorem dispatched (ok : invoke s h a = some (v,t)) : Invoked s h a v t := by
  cases a with
  | regex => exact matched ok
  | replace =>
    unfold invoke at ok
    obtain ⟨trace,hit,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next _ yes => cases done;exact ⟨trace,_,Replacement.dispatch_iff.mp hit,yes,rfl,rfl⟩
    next => cases done

def call (s : Text) (h : World) (m : Method) (args : List Text) :
    Option (Objects.Value × World) := do
  let u ← method (site m.kind) h (text s)
  let a ← parameters m (values args)
  invoke s u a

theorem suffix (a : Input) (s : Text) (h : World) (suffix : List Text) :
    call s h a.method (a.required ++ suffix) = call s h a.method a.required := by
  unfold call
  rw [(acquired a suffix h).2]
  have nil := (acquired a [] h).2
  rw [List.append_nil] at nil
  rw [nil]

def Called (s : Text) (h : World) (m : Method) (xs : List Text) (v : Objects.Value) (t : World) :=
  ∃ u a, StringMethodLoan.Resolved (site m.kind) h (text s) u ∧
    StringCalls.Arguments ((expressions xs).map StringSplitProbe.Expr.code) u (values xs) u ∧
    parameters m (values xs) = some a ∧ Invoked s u a v t

theorem called (ok : call s h m xs = some (v,t)) : Called s h m xs v t := by
  obtain ⟨u,read,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨arg,parsed,hit⟩ := Assign.bind_some_iff.mp a
  exact ⟨u,arg,found read,StringSplitProbe.evaluated _ _,parsed,dispatched hit⟩

end JsProof.Test262.StringUnusedFlags
