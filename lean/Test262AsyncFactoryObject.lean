import Test262GeneratorMetaGraph
import Test262AsyncConstructRealm

/-!
ECMA-262 (2025) §27.7. The intrinsic async constructor and its
prototype are present even though there is no global AsyncFunction
binding. Async closures carry callable, nonconstructible capability.
The shared role marker .builtIn is used only for these capabilities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open GeneratorMeta (World Store V Helpers key fn hidden link num str tag tagged flag
  objectProto functionProto functionCtor poisonCall)
open Objects (Object ObjectId Descriptor)

def ctor : ObjectId := 4
def base : ObjectId := 5

def constructorObject (parent proto : ObjectId) :=
  fn parent "AsyncFunction" 1 [link proto false]

def baseObject (parent constructor : ObjectId) : Object :=
  {prototype := some parent,properties := [
    hidden "constructor" (.object constructor),tagged "AsyncFunction"]}

def initial (helpers : Helpers) : World :=
  {helpers,heap := {extra := (),nodes := [
    {}, fn objectProto "" 0 [hidden "constructor" (.object functionCtor) true],
    {}, fn functionProto "Function" 1 [link functionProto false],
    constructorObject functionCtor base,baseObject functionProto ctor]},
   slots := [(ctor,.ctor),(base,.plain)]}

def allocate (h : World) (parent : ObjectId) (name : String) (arity : Nat) :=
  h.fresh .builtIn (fn parent name arity)

theorem graph (helpers : Helpers) :
    let h := initial helpers
    h.parent ctor = some (.object functionCtor) ∧ h.parent base = some (.object functionProto) ∧
    h.data ctor (key "prototype") = some (.object base) ∧
    h.data base (key "constructor") = some (.object ctor) ∧
    h.data base tag = some (str "AsyncFunction") ∧
    h.typeof (.object ctor) = "function" ∧ h.typeof (.object base) = "object" ∧
    (h.role ctor).constructible = true ∧ (h.role base).callable = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem constructor_descriptors (parent proto : ObjectId) :
    (constructorObject parent proto).own (key "length") = some (.data (num 1) false false true) ∧
    (constructorObject parent proto).own (key "name") =
      some (.data (str "AsyncFunction") false false true) ∧
    (constructorObject parent proto).own (key "prototype") =
      some (.data (.object proto) false false false) := ⟨rfl,rfl,rfl⟩

theorem prototype_descriptors (parent constructor : ObjectId) :
    (baseObject parent constructor).own (key "length") = none ∧
    (baseObject parent constructor).own (key "name") = none ∧
    (baseObject parent constructor).own (key "constructor") =
      some (.data (.object constructor) false false true) ∧
    (baseObject parent constructor).own tag =
      some (.data (str "AsyncFunction") false false true) := ⟨rfl,rfl,rfl,rfl⟩

theorem instance_properties (helpers : Helpers) (name : String) (arity : Nat) :
    let (id,h) := allocate (initial helpers) base name arity
    h.parent id = some (.object base) ∧ h.data id (key "name") = some (str name) ∧
    h.data id (key "length") = some (num arity) ∧
    h.data id (key "constructor") = some (.object ctor) ∧
    (h.role id).callable = true ∧ (h.role id).constructible = false ∧
    h.has id (key "prototype") = some false ∧
    Objects.Get poisonCall h.heap id (key "prototype") (.object id) 12
      (.normal .undef,h.heap) ∧
    h.instanceTest (.object id) functionCtor = some true ∧
    GeneratorMeta.Chain h.heap functionProto id 12 true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Objects.get_iff.mpr rfl,rfl,GeneratorMeta.ancestor_iff.mp rfl⟩

def extend (h : World) (proto : Bool) (v : V) : Option World := do
  let .object i ← h.read "AsyncFunction" | none
  let owner ← if proto then h.data i (key "prototype") else some (.object i)
  let .object id := owner | none
  AsyncConstruct.Foreign.put h id "x" v

theorem extensible (helpers : Helpers) (proto : Bool) (v : V) :
    ∃ h t, (initial helpers).bind "AsyncFunction" (.object ctor) = some h ∧
      extend h proto v = some t ∧
      Objects.Set poisonCall h.heap (if proto then base else ctor) (key "x") v
        (.object (if proto then base else ctor)) 12 (.normal true,t.heap) ∧
      t.data (if proto then base else ctor) (key "x") = some v := by
  cases proto <;> exact ⟨_,_,rfl,rfl,Objects.set_iff.mpr rfl,rfl⟩

def unbound (h : World) (name : String) : Bool :=
  (h.read name).isNone && !Realm.scriptNames.contains name

theorem inaccessible (helpers : Helpers) :
    unbound (initial helpers) "AsyncFunction" = true ∧
    unbound (initial helpers) "Function" = false ∧
    (initial helpers).data base (key "constructor") = some (.object ctor) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncFactory
