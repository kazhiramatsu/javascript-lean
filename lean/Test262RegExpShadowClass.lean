import Test262RegExpShadowRealm
import ObjectClassDefine
import ObjectRegExpConstruct

/-! The observed projection of a derived RegExp with one public exec
method, no fields and an implicit constructor. The parent supplies the
matcher and the actual NewTarget supplies the receiver prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpShadow
open Objects
open StringScripts (State World getter proto)
open RegExpIterator (functionPrototype)
open StringMatchIterator (ctor)
open RegExpExec (execKey)
open RegExpConstructor (protoKey ready complete)
open ClassDefinition (Heritage Selected Defined method)
open PrimitiveHome (key)

def heritage : Heritage State :=
  ⟨functionPrototype,RegExpKind.intrinsic.constructor,
    fun h i => Objects.get getter h i protoKey (.object i) 3⟩

def home := initial.nodes.length
def child := home+1
def overrideId := child+1
def derived := proto ctor [(protoKey,.data (.object home) false false false)]
def parent := proto StringFlags.prototype [(key "constructor",BoxedBrand.link child)]
def before := (((initial.allocate parent).2.allocate derived).2.allocate (proto functionPrototype)).2
def classHeap := before.setNode home (parent.put execKey (method overrideId))
def receiver := classHeap.nodes.length
def constructed := (classHeap.allocate (complete home)).2

def creation : RegExpConstructor.Ops State :=
  ⟨StringCalls.ops,child,home,getter,getter,3,fun _ => none,fun s f => s.isEmpty && f.isEmpty⟩

def frame : RegExpTemplate.Frame := ⟨receiver,[],[],⟨.empty,[],false,false⟩⟩

structure Class : Prop where
  global : RegExpTemplate.globalRef.Read initial
  select : Selected heritage initial (.object ctor) (.normal ⟨ctor,some StringFlags.prototype⟩,initial)
  fresh : initial.node home = none ∧ before.node home = some parent ∧
    before.node child = some derived ∧ before.node overrideId = some (proto functionPrototype)
  constructor : derived.prototype = some ctor
  prototype : parent.prototype = some StringFlags.prototype
  definesExec : Defined before home execKey (method overrideId) classHeap
  absent : creation.strings.isRegExp classHeap .undef = some (.normal false,classHeap)
  superCall : RegExpConstructor.Constructed creation [] .undef classHeap
    (.normal (ready receiver [] []),constructed)
  brand : classHeap.node receiver = none ∧ constructed.node receiver = some (complete home) ∧
    frame.slots receiver = some frame.pattern ∧ StringFlags.original frame.scope receiver = some []
  lookup : (RegExpMatch.Lookup.mk receiver execKey (.object overrideId)).Read constructed

theorem classDefinition : Class := by
  refine ⟨links.2.2.1,ClassDefinition.select_iff.mp rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,
    ClassDefinition.creates (o := parent) rfl rfl rfl,rfl,?_,⟨rfl,rfl,RegExpTemplate.original frame⟩,
    RegExpMatch.Lookup.read rfl⟩
  exact RegExpConstructor.construct_iff.mp rfl

end JsProof.Test262.RegExpShadow
