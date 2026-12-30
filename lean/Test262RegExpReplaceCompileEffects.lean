import Test262RegExpReplaceCompileEdit

/-! Distinguish the matcher used during collection from the slots
modified after collection. The callback bridge validates the actual
argument list, so later bodies may depend on the matched substring. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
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

structure Receiver where
  id : ObjectId
  pattern : Text
  flags : Text
  rule : Objects.RegExpContext.Rule

def Receiver.prior (x : Receiver) : Parsed := ⟨x.pattern,x.flags,.units x.rule⟩
def Receiver.scope (x : Receiver) := RegExpRecompile.scope x.id (original x.prior)

def slots (x : Receiver) : Objects.RegExpContext.Entry.Slots :=
  fun i => if x.id = i then some x.rule else none

def native (x : Receiver) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with getter := StringFlags.getter x.scope}

def library (x : Receiver) : Objects.RegExpMatches.Ops State where
  exec := Objects.RegExpContext.Entry.dispatch (native x) (slots x) builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun s => s.length + 2

def installed (x : Receiver) (act : Action) (fn : ObjectId) :=
  install (library x) fn act

abbrev Effect := World → List Objects.Value → World → Prop

def Implements (x : Receiver) (e : Edit) (act : Action) (P : Effect) :=
  ∀ {h args v t}, act h .undef args = some (.normal v,t) →
    P h args t ∧ Edited x.id e h t ∧ v = text e.result

def body (x : Receiver) (name : String) (e : Edit) : Action := fun h _ _ => do
  if (RegExpBirth.lookup name x.id).check h then
    let t ← edit x.id e h
    return (.normal (text e.result),t)
  else none

def global (x : Receiver) (name : String) : Effect :=
  fun h _ _ => (RegExpBirth.lookup name x.id).Read h

theorem binding (x : Receiver) (name : String) (e : Edit) :
    Implements x e (body x name e) (global x name) := by
  intro h args v t ok
  unfold body at ok
  split at ok
  next lhs =>
    obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨Lookup.read lhs,edited set,rfl⟩
  next => cases ok

theorem callback (link : Implements x e act P)
    (ok : functional (installed x act fn).exec s m (.object fn) h = some (.normal result,t)) :
    ∃ u, P h (parameters s m) u ∧ Edited x.id e h u ∧
      Strings.Coerced (installed x act fn).exec.strings u (text e.result) .string
        (installed x act fn).exec.strings.codec.asText (.normal result,t) := by
  have calls := (RegExpCallback.applies (library x) fn act).mp ok
  cases calls with
  | normal hit converted =>
    obtain ⟨visit,done,eq⟩ := link hit
    cases eq
    exact ⟨_,visit,done,converted⟩

end JsProof.Test262.RegExpReplaceCompile
