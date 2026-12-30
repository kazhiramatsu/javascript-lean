import Test262RegExpSplitInheritedInvoke

/-! Script-level let bindings retain TDZ before initialization.
The second call reuses the regexp and assigns the existing result
binding instead of declaring another variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitInherited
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
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpModifier (createRx Entered entered Decoded)
open RegExpItems (objId)
open RegExpGroupView (checkArray ComparedTo compared)
open TopLevel (Env)
open RegExpLexicalMatch (Local localValue local_iff Initialized stored)
open StringMatchIterator (ctor builtinExec)

structure Call where
  subject : Text
  expected : List Values.Datum
  deriving Lean.ToExpr

structure Program where
  name : String
  result : String
  pattern : Text
  before : Call
  after : Call
  deriving Lean.ToExpr

def Program.source (p : Program) : RegExpModifier.Source :=
  ⟨⟨p.pattern,some [105]⟩,false⟩

structure Frame where
  rx : ObjectId
  slots : List (ObjectId × Text)
  env : Env
  deriving Lean.ToExpr

def Frame.scope (x : Frame) : StringFlags.Scope := {slots := x.slots}

def beginCase (p : Program) : Option (Frame × World) := do
  let e ← RegExpTrack.start initial false [p.name,p.result]
  let (_,i,r) ← createRx ⟨moved,{}⟩ p.source
  let f ← e.initialize (key p.name) (.object i)
  return (⟨i,r.scope.slots,f⟩,r.heap)

def Began (p : Program) (x : Frame) (h : World) :=
  ∃ e lit r, (∀ strict, RegExpTrack.Started initial strict false [p.name,p.result] e ∧
      Copied strict ∧ Initialized strict e p.name (.object x.rx) x.env) ∧
    Entered ⟨moved,{}⟩ p.source lit x.rx r ∧ x.scope = r.scope ∧ r.heap = h ∧
    StringFlags.original x.scope x.rx = some [105]

theorem began (ok : beginCase p = some (x,h)) : Began p x h := by
  unfold beginCase at ok
  obtain ⟨e,decl,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨lit,i,r⟩,alloc,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,init,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  have known := entered alloc
  refine ⟨e,lit,r,fun strict => ⟨RegExpTrack.started strict decl,transferred strict,
    stored strict init⟩,known,?_,rfl,?_⟩
  · unfold createRx at alloc
    split at alloc
    next =>
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp alloc
      cases done
      rfl
    next => cases alloc
  · change StringFlags.original r.scope i = some _
    obtain ⟨_,_,_,_,_,decoded,_⟩ := known.initialized
    exact known.flags.trans (congrArg some decoded.flags)

def update (e : Env) (n : String) (v : Objects.Value) : Bool → Option Env
  | true => e.initialize (key n) v
  | false => do
    let some ⟨some _,true⟩ := TopLevel.find (key n) e.locals | none
    return e.push (key n) ⟨some v,true⟩

def Updated (e : Env) (n : String) (v : Objects.Value) (first : Bool) (f : Env) :=
  ∀ strict, (if first then Initialized strict e n v f
    else e.assign (.script strict) (key n) v = some f) ∧ Local strict f n v ∧ e.target = f.target

theorem updated (ok : update e n v first = some f) : Updated e n v first f := by
  intro strict
  cases first with
  | true =>
    have init := stored strict ok
    exact ⟨init,init.read,init.unmodified⟩
  | false =>
    rw [update] at ok
    split at ok
    next old hit =>
      cases ok
      refine ⟨?_,TopLevel.read_head ..,rfl⟩
      change e.assign (.script strict) (key n) v = _
      unfold Env.assign
      rw [hit]
    next => cases ok

end JsProof.Test262.RegExpSplitInherited
