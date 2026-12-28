import Test262IteratorMembersRead
import Test262IntrinsicOwnMaterialize

/-!
FromPropertyDescriptor materializes a fresh ordinary object.
Calling the getter explicitly must preserve the supplied receiver.
When verifying the accessor, the helper reads the constructor,
attempts a write to a setterless property, reads back the unchanged
constructor and finally removes the configurable property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)

def fromSpecies (h : World) :=
  h.fresh .plain (IntrinsicOwn.materialize 0 speciesDesc)

def desc := (fromSpecies start).2

structure Materialized (h : World) : Prop where
  original : h.heap.node arrayId = some (array false)
  present : (array false).own speciesKey = some speciesDesc
  created : IntrinsicOwn.getOwnDescriptor h.heap arrayId 0 speciesKey =
    some (.normal (.object (fromSpecies h).1),(fromSpecies h).2.heap)
  getter : Reads (fromSpecies h).2 (fromSpecies h).1 (key "get") (.object getterId)
  setter : Reads (fromSpecies h).2 (fromSpecies h).1 (key "set") .undef
  callable : ((fromSpecies h).2.role getterId).callable = true

theorem installed : Materialized start :=
  ⟨rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def newThis := (world false .plain).fresh .plain {prototype:=some 0}

theorem same_this (h : Store) (self : V) :
    invoke getterId self [] h = (.normal self,h) := rfl

structure Called (z : World) : Prop where
  roots : Roots (world false .plain)
  ordinary : newThis.2.heap.node newThis.1 = some {prototype:=some 0}
  obtained : Materialized newThis.2
  called : invoke getterId (.object newThis.1) [] (fromSpecies newThis.2).2.heap =
    (.normal (.object newThis.1),z.heap)
  final : z = (fromSpecies newThis.2).2

theorem returned : Called (fromSpecies newThis.2).2 :=
  ⟨roots _ _,rfl,⟨rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,same_this ..,rfl⟩

def deleted : World :=
  {desc with heap:=desc.heap.setNode arrayId ((array false).erase speciesKey)}

structure Accessor (z : World) : Prop where
  roots : Roots start
  descriptor : Materialized start
  before : Reads desc arrayId speciesKey (.object arrayId)
  trial : GeneratorMeta.trialValue (.object arrayId) = some (str "unlikelyValue")
  rejected : Set invoke desc.heap arrayId speciesKey (str "unlikelyValue")
    (.object arrayId) 1 (.normal false,desc.heap)
  after : Reads desc arrayId speciesKey (.object arrayId)
  unequal : Properties.same (.object arrayId) (str "unlikelyValue") = false
  hidden : speciesDesc.enumerable = false
  removed : Properties.delete desc.heap arrayId speciesKey = some (.normal true,z.heap)
  absent : (z.heap.node arrayId).bind (fun o => o.own speciesKey) = none
  final : z = deleted

theorem tested : Accessor deleted :=
  ⟨roots _ _,installed,get_iff.mpr rfl,rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl,
    rfl,rfl,rfl,rfl⟩

def Site.source : Site → World
  | .species .. => desc
  | _ => start

def Site.owner : Site → ObjectId
  | .species _ => getterId
  | .data m _ => m.id
  | .unscopables => protoId

def Site.field : Site → Key
  | .species f | .data _ f => f.field
  | .unscopables => scopeKey

def Site.Located : Site → Prop
  | .species _ => Materialized start
  | .data m _ => Reads start protoId (key m.name) (.object m.id) ∧
      (start.role m.id).callable = true
  | .unscopables => Reads start protoId scopeKey (.object listId)

theorem Site.located (s : Site) : s.Located := by
  cases s with
  | species => exact installed
  | data m => exact ⟨(method m).1,(method m).2.1⟩
  | unscopables => exact scope_holder.1

def inspect (s : Site) (q : Probe) : Option World := do
  let (_,t) ← q.run s.source s.owner s.field
  return t

def Probed (s : Site) (q : Probe) (h : World) : Prop :=
  Roots start ∧ s.Located ∧ ∃ d, GeneratorMeta.Probed s.source s.owner s.field q d h

theorem inspected {s q h} (ok : inspect s q = some h) : Probed s q h := by
  obtain ⟨⟨_,_⟩,hit,rest⟩ := unpack ok
  cases rest
  exact ⟨roots _ _,s.located,_,GeneratorMeta.probed hit⟩
end JsProof.Test262.IteratorMembers
