import Test262TypedCtorNewSyntax
import ObjectTypedExtensibility
import ObjectLineage
import Test262TypedArrayIndexSearch

/-!
Use the ordinary projection at the same object identifier as
the typed-array slot projection. The constructor key is classified
before the inherited read. Closing a donor updates its own ordinary
node. Every fresh allocation starts extensible.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrayFamily (address holderNode own_key)
open TypedArrays.Extensibility (prevent)
open SpeciesConstructor (ctorKey)

abbrev World := Heap Unit
def raw : World := ⟨List.replicate targetId {},()⟩
def root (e : Element) := holderNode e .prototype (.named "constructor")
def fresh (e : Element) : Object := {prototype := some (address .prototype e)}
def parent (e : Element) := raw.setNode (address .prototype e) (root e)
def view (e : Element) := ((parent e).allocate (fresh e)).2

theorem placed (e : Element) :
    ((parent e).allocate (fresh e)).1 = targetId := by
  change (raw.nodes.set _ _).length = targetId
  rw [List.length_set]
  exact List.length_replicate

theorem nodes (e : Element) :
    (view e).node targetId = some (fresh e) ∧
    (view e).node (address .prototype e) = some (root e) := by
  have found : raw.node (address .prototype e) = some {} := by cases e <;> rfl
  obtain h := (parent e).node_allocate (fresh e)
  rw [placed] at h
  exact ⟨h,Heap.allocate_preserves (Heap.node_setNode found (root e)) _⟩

def Projected (e : Element) (a : Snapshot) : Prop :=
  (parent e).node a.record.id = none ∧
  Integrity.ordinary.extensible (view e) a.record.id = some (.normal true,view e) ∧
  (∀ r, Lineage.objectGet r (view e) (.object a.record.id) =
    some (.normal (.object (address .prototype e)),view e)) ∧
  ∀ call : Calls Unit,
    TypedArrayIndex.fetch call a (view e) ctorKey (.object a.record.id) 2 =
      some (.normal (.object (address .constructor e)),view e)

theorem projected (e : Element) (a : Snapshot) (id : a.record.id = targetId) :
    Projected e a := by
  have ok := TypedArrays.Extensibility.open_fresh (parent e) (address .prototype e)
  change (parent e).node ((parent e).allocate (fresh e)).1 = none ∧
    Integrity.ordinary.extensible (view e) ((parent e).allocate (fresh e)).1 =
      some (.normal true,view e) at ok
  rw [placed] at ok
  rw [Projected,id]
  refine ⟨ok.1,ok.2,?_,?_⟩
  · intro r
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,(nodes e).1,rfl⟩
  · intro call
    have ordinary : TypedArrayIndex.Classified ctorKey .ordinary :=
      TypedArrayIndex.classified_iff.mp rfl
    rw [TypedArrayIndex.ordinary_fetch ordinary,id]
    apply get_iff.mp
    refine ⟨_,.parent (nodes e).1 rfl rfl (.own (nodes e).2 ?_),
      .data (w:=true) (e:=false) (c:=true)⟩
    exact own_key e .prototype (.named "constructor")

def donor (e : Element) := (Layout.mk e 0 (some 0)).record (.live 0)
def stopped (e : Element) := (view e).setNode targetId (Integrity.close (fresh e))

theorem closed (e : Element) :
    prevent (donor e) ⟨true,false⟩ (view e) = some (.normal true,stopped e) ∧
    Integrity.ordinary.extensible (stopped e) targetId = some (.normal false,stopped e) :=
  TypedArrays.Extensibility.succeeded (w := donor e) (nodes e).1 rfl

theorem fresh_after_closed (src e : Element) :
    let (i,t) := (stopped src).allocate (fresh e)
    i ≠ targetId ∧
    Integrity.ordinary.extensible t i = some (.normal true,t) ∧
    Integrity.ordinary.extensible t targetId = some (.normal false,t) := by
  have node : (stopped src).node targetId = some (Integrity.close (fresh src)) :=
    Heap.node_setNode (nodes src).1 _
  have succ := TypedArrays.Extensibility.open_fresh (stopped src) (address .prototype e)
  let pair := (stopped src).allocate (fresh e)
  refine ⟨?_,succ.2,?_⟩
  · intro eq
    have absent : (stopped src).node pair.1 = none := succ.1
    rw [show pair.1 = targetId from eq,node] at absent;cases absent
  · change (do let o ← pair.2.node targetId; pure (Completion.normal o.extensible,pair.2)) = _
    rw [show pair.2.node targetId = _ from Heap.allocate_preserves node (fresh e)];rfl
end JsProof.Test262.TypedCtorNew
