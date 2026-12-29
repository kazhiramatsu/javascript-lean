import Test262HTMLDDAHeritageGate

/-! Empty bodies give the default derived constructor and the empty
base function. Construction forwards the derived constructor as
NewTarget, so the receiver is born with the derived prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAHeritage
open Objects
open HTMLDDAGetMethod (Trace World slot root tag)
open HTMLDDAIterator (call)
open GeneratorMeta (key)
open ClassDefinition (Parent Heritage Selected select Defined install install_iff)

def parentFn (p : ObjectId) : Object :=
  {prototype := some fnProto,properties := [(protoKey,.data (.object p) true false false)]}
def back := key "constructor"
def original : Object := {prototype := some root,properties := [(back,ClassDefinition.method base)]}
def ordinary (p : ObjectId) : World :=
  {rootFunctions with nodes := rootFunctions.nodes ++ [parentFn p,original]}
def read (h : World) (i : ObjectId) :=
  Objects.get call h i protoKey (.object i) h.nodes.length

def baseGate : Heritage Trace := ⟨fnProto,fun i => decide (i = base),read⟩
def parent : Parent := ⟨base,some slot⟩
def inherited : Object := {prototype := some slot}
def derived : Object := {prototype := some base}
def allocated := (((ordinary slot).allocate inherited).2.allocate derived).2
def childDesc := Descriptor.data (.object subclassProto) false false false
def prepared := allocated.setNode subclass (derived.put protoKey childDesc)
def ready := prepared.setNode subclassProto (inherited.put back (ClassDefinition.method subclass))
def receiver : Object := {prototype := some subclassProto}
def value := ready.nodes.length
def output := (ready.allocate receiver).2

def define (h : World) (p : Parent) : Option (ObjectId × World) := do
  let (pr,h) := h.allocate {prototype := p.proto}
  let (c,h) := h.allocate {prototype := some p.ctor}
  let (.normal _,h) ← install h c protoKey (.data (.object pr) false false false) | none
  let (.normal _,h) ← install h pr back (ClassDefinition.method c) | none
  return (c,h)

def construct (h : World) (ctor : ObjectId) : Option (ObjectId × World) := do
  let node ← h.node ctor
  let some parentFn := node.prototype | none
  guard (baseGate.constructor parentFn)
  let (.normal (.object proto),t) ← read h ctor | none
  return t.allocate {prototype := some proto}

def build : Option (ObjectId × World) := do
  let h := ordinary oldProto
  let (.normal true,h) ← Objects.set call h base protoKey tag (.object base) h.nodes.length | none
  let (.normal p,h) ← select baseGate h (.object base) | none
  let (ctor,h) ← define h p
  construct h ctor

def Assigned : Prop :=
  let h := ordinary oldProto
  let t := ordinary slot
  Objects.Set call h base protoKey tag (.object base) h.nodes.length (.normal true,t) ∧
  Get call t base protoKey (.object base) t.nodes.length (.normal tag,t) ∧
  Selected baseGate t (.object base) (.normal parent,t)

theorem inherited_object : Assigned :=
  ⟨set_iff.mpr rfl,get_iff.mpr rfl,allowed_object baseGate _ _ _ rfl rfl⟩

def Constructed : Prop :=
  Assigned ∧
  Defined allocated subclass protoKey childDesc prepared ∧
  Defined prepared subclassProto back (ClassDefinition.method subclass) ready ∧
  define (ordinary slot) parent = some (subclass,ready) ∧
  Get call ready subclass protoKey (.object subclass) ready.nodes.length
    (.normal (.object subclassProto),ready) ∧
  ready.node value = none ∧ output.node value = some receiver ∧
  construct ready subclass = some (value,output) ∧
  build = some (value,output) ∧ output.extra = []

theorem constructed : Constructed :=
  ⟨inherited_object,install_iff.mp rfl,install_iff.mp rfl,rfl,get_iff.mpr rfl,
   ready.allocate_fresh receiver,ready.node_allocate receiver,rfl,rfl,rfl⟩

end JsProof.Test262.HTMLDDAHeritage
