import Test262RegExpSplitInheritedChange

/-! Keep the receiver's original i slot. The sticky clone takes
the flags from ordinary lookup instead of the receiver's slot. -/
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
open Objects.RegExpContext (Rule)
open Objects.RegExpContext.Entry (dispatch)

def observed (first : Bool) : Text := if first then [105] else []
def expected (first : Bool) : Descriptor := if first then accessor else .fresh (text [])

structure Context where
  rx : ObjectId
  pattern : Text
  scope : StringFlags.Scope
  first : Bool
  literal : Literal

def options (c : Context) := RegExpSplit.sticky (observed c.first)

def input (pat : Text) (first : Bool) : RegExpFault.Input :=
  ⟨pat,some (RegExpSplit.sticky (observed first))⟩

def intrinsic (c : Context) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps c.scope c.rx none with
    original := fun i => if c.rx = i then some c.pattern else none
    accepts := fun pattern flags => decide (pattern = c.pattern ∧ flags = options c)}

def build (c : Context) : RegExpMatch.Construct := fun h ctorId i f =>
  if ctorId = ctor ∧ i = c.rx then RegExpConstructor.run (intrinsic c) h i f else none

def slots (c : Context) (m : Matcher) (i : ObjectId) : Option Rule :=
  if i = m.id ∧ m.pattern = some c.pattern ∧ m.flags = some (options c)
  then some c.literal.rule else none

def ops (c : Context) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations c.scope none (build c),
    fun m => dispatch RegExpSteps.ops (slots c m) builtinExec,1,RegExpParts.budget,512⟩

theorem built (ok : build c h ctorId i f = some out) :
    ctorId = ctor ∧ i = c.rx ∧ RegExpConstructor.Built (intrinsic c) h i f out := by
  unfold build at ok
  split at ok
  next hit => exact ⟨hit.1,hit.2,RegExpConstructor.run_iff.mp ok⟩
  next => cases ok

theorem flags_changed (first : Bool) (pat : Text) :
    (input pat first).code = (if first then [105,121] else [121]) := by
  cases first <;> rfl

theorem sticky (compiled : RegExpModifier.compile (input c.pattern c.first) = some c.literal)
    (m : Matcher) (id : ObjectId) (ok : slots c m id = some rule) :
    id = m.id ∧ m.pattern = some c.pattern ∧ m.flags = some (options c) ∧
    Decoded (input c.pattern c.first) c.literal ∧ rule = c.literal.rule := by
  unfold slots at ok
  split at ok
  next hit =>
    cases ok
    exact ⟨hit.1,hit.2.1,hit.2.2,RegExpModifier.decoded compiled,rfl⟩
  next => cases ok

end JsProof.Test262.RegExpSplitInherited
