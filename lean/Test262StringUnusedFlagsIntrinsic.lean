import Test262StringUnusedFlagsInputs

/-! Match and search with primitive patterns first attempt the symbol
protocol. The absent method falls back to RegExpCreate with an empty
flags list, followed by Invoke on the newly allocated object. -/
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

def request (b : Bool) (s q : Text) : Protocol.Input :=
  ⟨StringProtocolOverride.protocol (tag b),text s,text q,.undef⟩

def intrinsic (b : Bool) (x : Frame) (u : World) (s : Text) :=
  if b then Objects.RegExpQuery.run (library x).exec u (.object x.id) (text s)
  else Objects.RegExpMatches.run (library x) u (.object x.id) (text s)

def Intrinsic (b : Bool) (x : Frame) (u : World) (s : Text) (out : Outcome State Objects.Value) :=
  if b then Objects.RegExpQuery.Executed (library x).exec u (.object x.id) (text s) out
  else Objects.RegExpMatches.Executed (library x) u (.object x.id) (text s) out

theorem invoked (ok : intrinsic b x h s = some out) : Intrinsic b x h s out := by
  cases b <;> simp only [intrinsic,Intrinsic,Bool.false_eq_true,↓reduceIte] at *
  · exact Objects.RegExpMatches.run_iff.mp ok
  · exact Objects.RegExpQuery.run_iff.mp ok

def regex (b : Bool) (s q : Text) (h : World) : Option (Objects.Value × World) := do
  let (.normal none,t) ← Protocol.run .es2025 StringSplit.dispatch (request b s q) h | none
  let (.normal subject,v) ← Strings.toText StringCalls.ops t (text s) | none
  let (x,u) ← RegExpTemplate.create true q [] v
  guard ((hook b x).check u)
  let (.normal value,w) ← intrinsic b x u subject | none
  return (value,w)

def Matched (b : Bool) (s q : Text) (h : World) (value : Objects.Value) (w : World) :=
  ∃ t subject v x u,
    Protocol.Executed .es2025 StringSplit.dispatch (request b s q) h (.normal none,t) ∧
    Strings.Coerced StringCalls.ops t (text s) .string StringScripts.codec.asText
      (.normal subject,v) ∧
    RegExpTemplate.Created true q [] v x u ∧ (hook b x).Read u ∧
    Intrinsic b x u subject (.normal value,w)

theorem matched (ok : regex b s q h = some (value,w)) : Matched b s q h value w := by
  obtain ⟨_,a,d⟩ := Assign.bind_some_iff.mp ok
  split at d
  next =>
    obtain ⟨_,c,e⟩ := Assign.bind_some_iff.mp d
    split at e
    next =>
      obtain ⟨⟨_,_⟩,f,g⟩ := Assign.bind_some_iff.mp e
      obtain ⟨_,j,k⟩ := Assign.bind_some_iff.mp g
      obtain ⟨_,l,m⟩ := Assign.bind_some_iff.mp k
      split at m
      next =>
        cases m
        exact ⟨_,_,_,_,_,Protocol.run_iff.mp a,Strings.coerce_iff.mp c,
          RegExpTemplate.created f,Lookup.read (GeneratorMeta.guarded j),invoked l⟩
      next => cases m
    next => cases e
  next => cases d

end JsProof.Test262.StringUnusedFlags
