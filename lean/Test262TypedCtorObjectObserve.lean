import Test262TypedCtorObjectRun
import ObjectHasInstance
import Test262TypedFromTruncateRun

/-!
Use the actual post-conversion heap for the direct prototype,
ordinary instanceof and inherited constructor lookup. The static
descriptor decoder accepts only data properties. A truncated array
must actually be empty, including all indexed own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End Phase)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open Iteration
open GeneratorControl (Flow)

open IteratorPlan (staticRead static_get)
open SpeciesConstructor (ctorKey)

def instanceOps : HasInstance.Ops State where
  callable _ i := decide (i = typed)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := get ArraySize.inert h i ConstructorRealm.protoKey (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

abbrev Shape (h : Memory) (i : ObjectId) :=
  h.node i = some (ConstructorRealm.instanceObject customProto) ∧
  staticRead h i ctorKey = some (.object typed) ∧
  staticRead h typed ConstructorRealm.protoKey = some (.object customProto) ∧
  Lineage.contains h i customProto = some true

structure Identity (h : Memory) (i : ObjectId) : Prop where
  prototype : ∀ r, Lineage.objectGet r h (.object i) = some (.normal (.object customProto),h)
  belongs : HasInstance.ResultOf instanceOps h (.object typed) (.object i) (.normal true,h)
  constructor : ∀ (a : TypedArrayIndex.Snapshot), a.record.id = i →
    ∀ call : Calls State, TypedArrayIndex.fetch call a h ctorKey (.object i) h.nodes.length =
      some (.normal (.object typed),h)

theorem identity {h i} (ok : Shape h i) : Identity h i := by
  obtain ⟨node,parent,prot,has⟩ := ok
  constructor
  · intro r
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,node,rfl⟩
  · have seen := get_iff.mp (static_get prot (ArraySize.inert (S:=State)))
    refine ⟨_,seen,.walked ?_⟩
    change HasInstance.ordinaryWalk h i customProto = _
    rw [HasInstance.ordinaryWalk,has];rfl
  · intro a eq call
    have ordinaryKey : TypedArrayIndex.Classified ctorKey .ordinary :=
      TypedArrayIndex.classified_iff.mp rfl
    rw [TypedArrayIndex.ordinary_fetch ordinaryKey,eq]
    exact get_iff.mp (static_get parent call)

def clean (s : Source) (h : Memory) :=
  match s with
  | .cut p => TypedFromTruncate.removed {(TypedFromTruncate.initial p) with nodes:=h.nodes}
  | _ => true

def Clean (s : Source) (h : Memory) :=
  ∀ p, s = .cut p → p.truncate = 0 →
    TypedFromTruncate.Emptied {(TypedFromTruncate.initial p) with nodes:=h.nodes}

theorem cleaned {s h} (ok : clean s h = true) : Clean s h := by
  intro p eq _
  subst s
  exact TypedFromTruncate.emptied ok

abbrev Complete (p : Program) (result : End State) (a : Place) :=
  result.phase = .result ∧ result.status = .normal (.object a.target) ∧
  result.heap.extra.bad = false ∧ result.heap.extra.events.reverse = p.source.order ∧
  result.heap.extra.raw = p.source.raw ∧ a.count = p.n ∧
  p.source.raw.length = p.n ∧ p.n < 10 ∧ a.target = (initial p.source).nodes.length ∧
  a.block ≠ a.target ∧ Shape result.heap a.target

def finish (p : Program) (z : End State) :=
  match z.heap.extra.place with
  | none => false
  | some a => decide (Complete p z a) && clean p.source z.heap

structure Result (p : Program) (z : End State) (a : Place) : Prop where
  installed : z.heap.extra.place = some a
  order : Complete p z a
  emptied : Clean p.source z.heap
  identity : Identity z.heap a.target

theorem finished {p z} (ok : finish p z = true) : ∃ a, Result p z a := by
  rw [finish] at ok
  cases slot : z.heap.extra.place with
  | none => rw [slot] at ok;cases ok
  | some a =>
    rw [slot] at ok
    obtain ⟨status,source⟩ := Bool.and_eq_true_iff.mp ok
    have done := of_decide_eq_true status
    exact ⟨a,slot,done,cleaned source,identity done.2.2.2.2.2.2.2.2.2.2⟩
end JsProof.Test262.TypedCtorObject
