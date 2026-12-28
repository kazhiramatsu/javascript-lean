import ObjectForInHidden
import Test262RegExpSourceRealm
import Test262OwnCheckRules

/-! The RegExp constructor inherits Object.prototype predicates
through Function.prototype. The observed function, its own prototype
property, and the symbol getter are distinct nodes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpProperties
open Objects
open StringScripts (World State proto)
open PrimitiveHome (key)
open StringMatchIterator (ctor species speciesGetter)
open RegExpIterator (functionPrototype)
open RegExpMatch (Lookup Resolved resolved)
open OwnCheck (API)

def home := RegExpSource.initial.heap
def hasId := home.nodes.length
def enumId := hasId + 1

def initial : World :=
  let root := (home.node 0).getD {}
  let obj := (root.put (key "hasOwnProperty") (BoxedBrand.link hasId)).put
    (key "propertyIsEnumerable") (BoxedBrand.link enumId)
  let h := (home.setNode 0 obj).setNode speciesGetter (proto functionPrototype)
  {h with nodes := h.nodes ++ [proto functionPrototype,proto functionPrototype]}

def ownPath : Lookup := ⟨ctor,key "hasOwnProperty",.object hasId⟩
def enumPath : Lookup := ⟨ctor,key "propertyIsEnumerable",.object enumId⟩
def name := Assignments.ascii "prototype"
def target := Key.string name
def field := Descriptor.data (.object StringFlags.prototype) false false false

def visible (i : ObjectId) (k : Key) := i == ctor && decide (k = target)

def Invoked (a : API) (result : Bool) :=
  ∀ ops : Conversion.Operations State,
    OwnCheck.Probe.Checked ops Symbols.Constant.toPrimitive.id visible a (.object ctor)
      (.primitive (.text name)) initial (.normal (.primitive (.flag result)),initial)

structure Present : Prop where
  intrinsic : RegExpModifier.ctorName.Read initial
  lookup : ownPath.Read initial
  descriptor : ∃ o, initial.node ctor = some o ∧ o.own target = some field
  answer : Invoked .hasOwnProperty true

theorem present : Present :=
  ⟨Lookup.read rfl,Lookup.read rfl,⟨_,rfl,rfl⟩,fun _ => OwnCheck.Probe.run_iff.mp rfl⟩

structure Hidden : Prop where
  first : Present
  lookup : enumPath.Read initial
  answer : Invoked .propertyIsEnumerable false
  walk : ForIn.Walk ForIn.still initial (ForIn.start ctor) [] initial
  guard : ∀ action, ForIn.Walk (ForIn.guarded name action) initial (ForIn.start ctor) [] initial

theorem hidden : Hidden := by
  have walk : ForIn.Walk ForIn.still initial (ForIn.start ctor) [] initial :=
    ForIn.sound (fuel := 18) rfl
  obtain ⟨o,node,own⟩ := present.descriptor
  exact ⟨present,Lookup.read rfl,fun _ => OwnCheck.Probe.run_iff.mp rfl,walk,(walk.hidden node own rfl).2⟩

theorem no_updates {action : World → Option World}
    (w : ForIn.Walk (ForIn.guarded name action) initial (ForIn.start ctor) keys t) :
    keys = [] ∧ t = initial :=
  w.deterministic (hidden.guard action)

end JsProof.Test262.RegExpProperties
