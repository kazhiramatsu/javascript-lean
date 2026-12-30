import Test262RegExpReplaceCompile
import ObjectPartialGet
import ObjectStringHintKey

/-! The replacer reads its first argument as a string property key.
The lookup must find an own accessor, and the accessor performs the
edit on the regular expression captured in its outer function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceGetter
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
open RegExpReplaceCompile (Edit Receiver Edited edit edited Implements Effect fnObject initial send Sent sent)

structure Names where
  receiver : String
  table : String
  functionName : String
  argument : String
  dest : String
  deriving Lean.ToExpr

structure Getter where
  names : Names
  edit : Edit
  owner : ObjectId
  method : ObjectId

def Getter.property (g : Getter) := Objects.Descriptor.accessor (some g.method) none true true

def render : Values.Datum → Option Text
  | .text s => some s
  | _ => none

theorem as_key (s : Text) (h : World) :
    Conversion.StringKey.Converts render StringScripts.conversion StringScripts.operations.toPrimitive
      h (text s) (.normal (.string s),h) := Conversion.StringKey.run_iff.mp rfl

def invoke (x : Receiver) (g : Getter) : PartialAccess.Calls? State := fun f this args h => do
  if f = g.method ∧ this = .object g.owner ∧ args = [] ∧
      localVar h g.names.receiver = some (.object x.id) then
    let t ← edit x.id g.edit h
    return (.normal (text g.edit.result),t)
  else none

def read (x : Receiver) (g : Getter) : Action := fun h _ args => do
  let .primitive (.text k) :: _ := args | none
  if localVar h g.names.table = some (.object g.owner) ∧
      search h g.owner (.string k) 2 = some (some ⟨g.owner,g.property⟩) then
    invoke x g g.method (.object g.owner) [] h
  else none

def Access (x : Receiver) (g : Getter) : Effect := fun h args t =>
  ∃ k rest, args = text k :: rest ∧
    localVar h g.names.table = some (.object g.owner) ∧
    localVar h g.names.receiver = some (.object x.id) ∧
    Conversion.StringKey.Converts render StringScripts.conversion StringScripts.operations.toPrimitive
      h (text k) (.normal (.string k),h) ∧
    Search h g.owner (.string k) 2 (some ⟨g.owner,g.property⟩) ∧
    ∀ fallback, Get (PartialAccess.complete (invoke x g) fallback) h g.owner (.string k)
      (.object g.owner) 2 (.normal (text g.edit.result),t)

theorem matched (x : Receiver) (g : Getter) : Implements x g.edit (read x g) (Access x g) := by
  intro h args v t ok
  unfold read at ok
  split at ok
  next _ k rest =>
    split at ok
    next hit =>
      have lookup := ok
      unfold invoke at ok
      split at ok
      next resolved =>
        obtain ⟨_,update,done⟩ := Assign.bind_some_iff.mp ok
        cases done
        refine ⟨⟨k,rest,rfl,hit.1,resolved.2.2.2,as_key _ _,search_iff.mpr hit.2,?_⟩,edited update,rfl⟩
        apply PartialAccess.get_iff.mp
        rw [PartialAccess.get,hit.2]
        exact lookup
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpReplaceGetter
