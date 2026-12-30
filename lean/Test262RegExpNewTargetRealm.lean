import ObjectRegExpReflect
import ObjectBoundMetadataRules
import ObjectLineage
import Test262RegExpCopy
import Test262RegExpArrayWatcher
import Test262RegExpDollarSuffix
import Test262RegExpCursorStore

/-! Fresh projected realm for a bound ordinary newTarget. Its
prototype is user-defined and distinct from the RegExp constructor.
The object returned by the getter is RegExp.prototype itself. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)

structure Program where
  signal : String
  original : String
  optionName : String
  output : String
  source : Text
  flagText : Text
  before : Bool
  assigned : Bool
  during : Bool
  after : Bool
  deriving Lean.ToExpr

def Program.names (p : Program) := [p.signal,p.original,p.optionName,p.output]

def base := RegExpStrictReset.initial.nodes.length
def reflect := base
def construct := base+1
def bindId := base+2
def getProto := base+3

def initial : World :=
  let h := RegExpStrictReset.initial
  let g := ((h.node globalId).getD {}).put (key "Reflect") (link reflect)
  let f := ((h.node functionPrototype).getD {}).put (key "bind") (link bindId)
  let o := ((h.node RegExpStrictReset.objectId).getD {}).put (key "getPrototypeOf") (link getProto)
  let t := ((h.setNode globalId g).setNode functionPrototype f).setNode RegExpStrictReset.objectId o
  let obj := proto 0 [(key "construct",link construct)]
  let fn := proto functionPrototype
  {t with nodes := t.nodes ++ [obj,fn,fn,fn]}

def reflectPath := [binding "Reflect" (.object reflect),⟨reflect,key "construct",.object construct⟩,
  RegExpModifier.ctorName]

def protoPath := [RegExpModifier.ctorName,RegExpModifier.proto]

def objectPath : List Lookup :=
  [binding "Object" (.object RegExpStrictReset.objectId),
   ⟨RegExpStrictReset.objectId,key "getPrototypeOf",.object getProto⟩]

theorem installed : Resolved initial (reflectPath ++ protoPath ++ objectPath ++
    RegExpStrictReset.paths) := resolved rfl

structure Origin where
  old : ObjectId
  translate : ObjectId
  flags : ObjectId
  rule : RegExpContext.Literal

structure Site extends Origin where
  args : ObjectId
  target : ObjectId
  bound : ObjectId
  hook : ObjectId

def Site.scope (x : Site) : StringFlags.Scope := {slots := [(x.old,x.rule.flags)]}

def Site.slots (x : Site) (p : Program) (i : ObjectId) : Option Parsed :=
  if i = x.old then some ⟨p.source,x.rule.flags,.units x.rule.rule⟩ else none

end JsProof.Test262.RegExpNewTarget
