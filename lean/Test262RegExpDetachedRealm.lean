import ObjectGlobalVar
import ObjectRegExpToString
import Test262RegExpAccessorDefine
import Test262RegExpModifierCreate
import ObjectArrayDenseForEach
import ObjectArrayCallbackTrace

/-! The fresh global inherits Object.prototype.toString. A Script
var may shadow it. The Array and RegExp prototype identities are
those of the existing intrinsic projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpDetached
open Objects
open Values (Datum Text)
open StringScripts (World State proto getter)
open RegExpIterator (globalId callId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)

def methodId := RegExpAttributes.initial.heap.nodes.length
def mapId := methodId+1
def typeId := methodId+2
def rangeId := methodId+3

def initial : World :=
  let h := RegExpAttributes.initial.heap
  let rx := ((h.node StringFlags.prototype).getD {}).put Conversion.toStringKey (BoxedBrand.link methodId)
  let array := ((h.node 1).getD {}).put (key "forEach") (BoxedBrand.link mapId)
  let global := ((h.node globalId).getD {}).put (key "TypeError") (BoxedBrand.link typeId)
  let t := ((h.setNode StringFlags.prototype rx).setNode 1 array).setNode globalId
    (global.put (key "RangeError") (BoxedBrand.link rangeId))
  let fn := proto functionPrototype
  {t with nodes := t.nodes ++ [fn,fn,fn,fn]}

def method : List Lookup := [RegExpModifier.ctorName,RegExpModifier.proto,
  ⟨StringFlags.prototype,Conversion.toStringKey,.object methodId⟩]

def iterator (i : ObjectId) : Lookup := ⟨i,key "forEach",.object mapId⟩
def global := Objects.Value.object globalId

theorem builtins :
    Resolved initial method ∧ Resolved initial RegExpAttributes.method ∧
    (iterator 1).Read initial ∧ Get getter initial globalId Conversion.toStringKey global 3
      (.normal (.object 3),initial) ∧
    (initial.node globalId).bind (·.own Conversion.toStringKey) = none ∧
    (∀ strict, TopLevel.Goal.thisValue globalId (.script strict) = global) :=
  ⟨resolved rfl,resolved rfl,RegExpMatch.Lookup.read rfl,get_iff.mpr rfl,rfl,fun _ => rfl⟩

inductive Call where
  | bare
  | via (receiver : Datum)
  deriving Lean.ToExpr

def Call.arg : Call → Datum
  | .bare => .undef
  | .via d => d

def Call.path : Call → List Lookup
  | .bare => []
  | .via _ => [⟨methodId,key "call",.object callId⟩]

def expected (typeError : Bool) : Lookup :=
  if typeError then ⟨globalId,key "TypeError",.object typeId⟩
  else ⟨globalId,key "RangeError",.object rangeId⟩

structure Program where
  fields : List Text
  argument : String
  message : Text
  alias : String
  target : Call
  typeError : Bool
  deriving Lean.ToExpr

end JsProof.Test262.RegExpDetached
