import ObjectDelete
import ObjectStringExpression
import Test262RegExpExecRealm
import Test262IntrinsicOwnMaterialize
import Test262RegExpLexicalMatchScope
import Test262RegExpTextSeparatorRead
import Test262RegExpArrowScan

/-! Copy the actual flags accessor, preserving its identity and
attributes. The getter is never invoked while reflecting on the
descriptor. Only the original own property is deleted. -/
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

def slot := Strings.Protocol.flags
def owner := StringFlags.prototype
def reflection := RegExpSplitRealm.initial.nodes.length
def initial : World :=
  let h := RegExpSplitRealm.initial
  let obj := (h.node objId).getD {}
  let c := obj.put (key "getOwnPropertyDescriptor") (BoxedBrand.link reflection)
  ((h.setNode objId c).allocate (proto functionPrototype)).2

def path : List Lookup :=
  [⟨globalId,key "Object",.object objId⟩,⟨objId,key "prototype",.object 0⟩]

def reads :=
  RegExpSplitRealm.definers ++ path ++
    [⟨globalId,key "Object",.object objId⟩,⟨objId,key "getOwnPropertyDescriptor",.object reflection⟩]

def accessor := Descriptor.accessor (some StringFlags.accessor) none false true
def descriptor := initial.allocate (IntrinsicOwn.materialize 0 accessor)
def hooks : Objects.Properties.Hooks State :=
  ⟨StringScripts.getter,fun _ i => decide (i = StringFlags.accessor)⟩
def copied : World :=
  let h := descriptor.2
  h.setNode 0 (((h.node 0).getD {}).put slot accessor)
def moved : World :=
  copied.setNode owner (((copied.node owner).getD {}).erase slot)

structure Copied (strict : Bool) : Prop where
  callee : Resolved initial reads
  receiver : Prototype initial initial
  own : IntrinsicOwn.getOwnDescriptor initial owner 0 slot =
      some (.normal (.object descriptor.1),descriptor.2)
  fresh : IntrinsicOwn.Fresh initial descriptor.2 0 descriptor.1 accessor
  defined : Objects.Properties.defineProperty .object hooks descriptor.2 3 (.object 0)
    slot (.object descriptor.1) = some (.normal (.object 0),copied)
  reread : Prototype copied copied
  removed : Deletion.Removed copied owner slot (.normal true,moved)
  mode : Deletion.enforce strict (.normal true,moved) = (.normal true,moved)
  retained : Search moved owner slot 3 (some ⟨0,accessor⟩)

theorem transferred (strict : Bool) : Copied strict :=
  ⟨resolved rfl,prototype_read rfl,rfl,IntrinsicOwn.created initial 0 accessor,
    rfl,prototype_read rfl,Deletion.remove_iff.mp rfl,rfl,search_iff.mpr rfl⟩

end JsProof.Test262.RegExpSplitInherited
