import Test262PromiseSurfaceSyntax

/-!
The selected own properties are attached to ordinary objects on the shared GeneratorMeta heap. Symbol.toStringTag and Symbol.species have distinct identities. The ordering check depends only on the length and name prefix, even with more properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Descriptor Object Key)
open GeneratorMeta (key objectProto functionProto fn hidden link str num)

-- Append the projected Promise and Object intrinsics to the shared realm.
def ctor : ObjectId := 11
def proto : ObjectId := 12
def getter : ObjectId := 13
def Method.id : Method → ObjectId
  | .recover => 14
  | .cleanup => 15
  | .chain => 16
def objectCtor : ObjectId := 17
def factory : ObjectId := 18

def speciesDescriptor := Descriptor.accessor (some getter) none false true

def constructorObject := fn functionProto "Promise" 1
    [link proto false,hidden "withResolvers" (.object factory) true,(speciesKey,speciesDescriptor)]

def methodSlot (m : Method) := hidden m.name (.object m.id) true

def prototypeObject : Object :=
  {prototype := some objectProto,properties := [methodSlot .recover,
    hidden "constructor" (.object ctor) true,methodSlot .cleanup,methodSlot .chain,
    GeneratorMeta.tagged "Promise"]}

def methodObject (m : Method) := fn functionProto m.name m.arity

def initial (helpers : Helpers) : World :=
  let world : World := {helpers}
  let (_,w) := world.fresh .ctor constructorObject
  let (_,w) := w.fresh .plain prototypeObject
  let (_,w) := w.fresh .builtIn (fn functionProto "get [Symbol.species]" 0)
  let (_,w) := w.fresh .builtIn (methodObject .recover)
  let (_,w) := w.fresh .builtIn (methodObject .cleanup)
  let (_,w) := w.fresh .builtIn (methodObject .chain)
  let (_,w) := w.fresh .ctor (fn functionProto "Object" 1 [link objectProto false])
  let (_,w) := w.fresh .builtIn (fn functionProto "withResolvers" 0)
  {w with symbol := 2}

def names (o : Object) := o.creationOrder.filter (fun k => match k with | .string _ => true | _ => false)

theorem relative_order (base : ObjectId) (name : String) (arity : Nat)
    (more : List (Key × Descriptor)) :
    ProxyCreate.ordered (names (fn base name arity more)) = true := rfl

theorem constructor_layout (h : Helpers) :
    (initial h).heap.node ctor = some constructorObject ∧
    ((initial h).role ctor).constructible = true ∧
    ((initial h).role ctor).callable = true ∧
    (initial h).data ctor (key "prototype") = some (.object proto) ∧
    (initial h).data proto (key "constructor") = some (.object ctor) ∧
    (initial h).parent proto = some (.object objectProto) ∧
    (initial h).data proto GeneratorMeta.tag = some (str "Promise") ∧
    ProxyCreate.ordered (names constructorObject) = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,relative_order ..⟩

theorem getter_layout (h : Helpers) :
    constructorObject.own speciesKey = some speciesDescriptor ∧
    (initial h).data getter (key "name") = some (str "get [Symbol.species]") ∧
    (initial h).data getter (key "length") = some (num 0) ∧
    ((initial h).role getter).callable = true ∧ ((initial h).role getter).constructible = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem method_layout (h : Helpers) (m : Method) :
    (initial h).heap.node m.id = some (methodObject m) ∧
    (initial h).data proto (key m.name) = some (.object m.id) ∧
    prototypeObject.own (key m.name) = some (.data (.object m.id) true false true) ∧
    ((initial h).role m.id).callable = true ∧ ((initial h).role m.id).constructible = false ∧
    (initial h).data m.id (key "length") = some (num m.arity) ∧
    (initial h).instanceTest (.object m.id) GeneratorMeta.functionCtor = some true := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseSurface
