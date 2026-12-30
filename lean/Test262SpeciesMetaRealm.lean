import Test262SpeciesMetaSites

/-! Retain both Symbol identities from PrimitiveHome. Extend the
current global with standard constructors and add the descriptor
method used by each query. Only the projected properties can be read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)

abbrev World := Heap Unit

def Family.node (f : Family) : Object :=
  GeneratorMeta.fn fnProto f.name f.arity
    [(key "prototype",.data (.object f.proto) false false false),(Site.species f).entry]

def Family.prototype (f : Family) : Object :=
  {prototype := some base,properties :=
    (key "constructor",.data (.object f.id) true false true) ::
      if f = .regexp then accessors.map (fun p => (Site.field p).entry) else []}

def globalNode : Object :=
  let o := PrimitiveHome.contents .current .global
  {o with properties := o.properties ++ families.map (fun f =>
    (key f.name,.data (.object f.id) true false true)) ++
    [(key "undefined",.data .undef false false false)]}

def objectId := address .current .object
def queryId := offset + 25
def queryKey := key "getOwnPropertyDescriptor"

def objectNode : Object :=
  (PrimitiveHome.contents .current .object).put queryKey (.data (.object queryId) true false true)

def initial : World :=
  ⟨((Symbols.world.nodes.set root globalNode).set objectId objectNode) ++
    families.map Family.node ++ families.map Family.prototype ++
    families.map (fun f => (Site.species f).fn) ++
    accessors.map (fun x => (Site.field x).fn) ++
    [GeneratorMeta.fn fnProto "getOwnPropertyDescriptor" 2],()⟩

theorem object_proto : initial.node base = some {} := rfl

theorem standard (f : Family) :
    initial.node f.id = some f.node ∧ initial.node f.proto = some f.prototype ∧
    f.node.own (key "prototype") = some (.data (.object f.proto) false false false) := by
  cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem descriptor (s : Site) :
    ∃ o, initial.node s.owner = some o ∧ o.own s.property = some s.desc := by
  cases s with
  | species f => cases f <;> exact ⟨_,rfl,rfl⟩
  | field p => cases p <;> exact ⟨_,rfl,rfl⟩

def trial := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))

theorem present (s : Site) :
    initial.node s.getter = some s.fn ∧
    s.fn.own (key "name") = some (.data s.value false false true) ∧ s.value ≠ trial := by
  cases s with
  | species f => cases f <;> exact ⟨rfl,rfl,by decide⟩
  | field p => cases p <;> exact ⟨rfl,rfl,by decide⟩

theorem primitive :
    initial.node symbol = some (Symbols.constructor .current) ∧
    (Symbols.constructor .current).own (key "species") =
      some (.data (.symbol Constant.species.id) false false false) :=
  ⟨rfl,Symbols.own_constant .current .species⟩

end JsProof.Test262.SpeciesMeta
