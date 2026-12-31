import Test262RegExpBirthFlags
import Test262RegExpEvalInvalidLiteral
import ObjectTag
import Test262PrimitiveSurface
import ObjectRegExpDisplay

/-! Static entry for a fresh Script variable and the ordinary Math
object. Its inherited toString must perform the ordinary @@toStringTag
read. The string fed to RegExpInitialize is the result of that call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalMath
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringFlags (Scope prototype)
open Assignments (ascii)
open RegExpConstructor (Ops ready raw zero sourceKey)

def mathId := RegExpMatch.initial.heap.nodes.length
def displayId := mathId + 1
def pattern := ascii "[object Math]"
def math : Objects.Value := .object mathId
def name := "__re"

def initial : World :=
  let h := RegExpMatch.initial.heap
  let root := (h.node globalId).getD {}
  let origin := (h.node prototype).getD {}
  let t := h.setNode globalId (root.put (key "Math") (BoxedBrand.link mathId))
  let u := t.setNode prototype (origin.put sourceKey (RegExpDisplay.descriptor displayId))
  {u with nodes := u.nodes ++ [proto 0 [(Tagging.tagKey,PrimitiveSurface.metadata .math)],
    proto functionPrototype]}

def before := (GlobalVar.introduce globalId initial (key name)).getD initial
def pending := before.allocate (raw prototype)
def regexpId := pending.1
def attached := pending.2.setNode regexpId StringFlags.literal
def after := (GlobalVar.place globalId attached (key name) (.object regexpId)).getD attached

def names : List Lookup := [RegExpModifier.ctorName,⟨globalId,key "Math",math⟩]

theorem introduced (strict : Bool) :
    GlobalVar.Introduced globalId strict initial (key name) before :=
  GlobalVar.introduced rfl strict

theorem stored (strict : Bool) :
    GlobalVar.Placed globalId StringScripts.getter strict attached (key name)
      (.object regexpId) after := GlobalVar.placed _ rfl strict

def tagging : Tagging.Operations State where
  realm := ⟨0,StringScripts.wrapperPrototype,fun state _ _ => state⟩
  brands := ⟨fun _ i => i == 1,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k r := Objects.get StringScripts.getter h i k r 3

def call (h : World) (f r : Objects.Value) (args : List Objects.Value) :=
  if f = .object 3 ∧ r = math ∧ args = [] then Tagging.run tagging h r else none

def strings : Strings.Ops State :=
  let original := (StringFlags.ops {}).strings
  {original with conversion := {original.conversion with call}}

def Selected : Prop :=
    Resolved before names ∧
    Get StringScripts.getter before mathId StringScripts.matchKey math 3 (.normal .undef,before) ∧
    strings.isRegExp before math = some (.normal false,before) ∧
    Get StringScripts.getter before StringMatchIterator.ctor RegExpConstructor.protoKey
      (.object StringMatchIterator.ctor) 3 (.normal (.object prototype),before)

theorem selected : Selected :=
  ⟨resolved rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩

def Tagged : Prop :=
    Get StringScripts.getter pending.2 mathId StringScripts.primitiveKey math 3
      (.normal .undef,pending.2) ∧
    Get StringScripts.getter pending.2 mathId Conversion.toStringKey math 3
      (.normal (.object 3),pending.2) ∧
    Get StringScripts.getter pending.2 mathId Tagging.tagKey math 3
      (.normal (.primitive (.text (ascii "Math"))),pending.2) ∧
    Tagging.Describes tagging pending.2 math (.normal (.primitive (.text pattern)),pending.2) ∧
    Strings.Coerced strings pending.2 math .string strings.codec.asText (.normal pattern,pending.2)

theorem tagged : Tagged :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,Tagging.sound rfl,Strings.coerce_iff.mp rfl⟩

end JsProof.Test262.RegExpEvalMath
