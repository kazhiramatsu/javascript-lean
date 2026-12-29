import Test262TypedGetterObserve
import ObjectDataViewAllocation
import ObjectPrototypeChangeRules

/-!
Brand checks look only at the receiver's internal slots. The explicit
Get of the descriptor's get property, the DataView allocation and the
prototype edge changed before the inherited-object probe are observable.
The target and child keep their typed-store identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

open TypedArrayFamily (address projection holder_node own_key)
open TypedArrayStates (inherited_getter)
open TypedArrayBrands (Observation)
open TypedArrays (live_iff live_length)

set_option exponentiation.threshold 4096
open TypedArrayBrands (abstractId prototypeId property accessor)
open TypedArrayStates (firstId)

def descriptor (g : Getter) := TypedArrayInstances.initial.push (.descriptor g.entry)

structure Located (g : Getter) : Prop where
  bound : TypedArrayInstances.initial.typedArray = some (.object abstractId)
  base : property TypedArrayInstances.initial (.object abstractId) (.named "prototype") =
    some (.returned (.object prototypeId))
  accessorId : accessor prototypeId g.key = some g.entry
  own : TypedArrayFamily.shared .prototype g.key =
    some (.accessor (some g.entry.id) none false true)
  get : property (descriptor g) (.object TypedArrayInstances.initial.next) (.named "get") =
    some (.returned (.object g.entry.id))

theorem located (g : Getter) : Located g :=
  ⟨rfl,rfl,by cases g <;> rfl,g.descriptor.2,rfl⟩

def Rejected (g : Getter) (h : TypedArrayBrands.Store) (i : ObjectId) :=
  h.slots i = none ∧
  TypedArrayBrands.call h (.object g.entry.id) (.object i) [] = some (.fail .slot)

theorem rejected {g : Getter} {h : TypedArrayBrands.Store} {i : ObjectId}
    (supported : g ≠ .tag) (miss : h.slots i = none) : Rejected g h i := by
  have ret : g.result = .fail .slot := by
    cases g <;> first | rfl | exact False.elim (supported rfl)
  exact ⟨miss,(g.apply (receiver:=.object i) (h:=h) (by rw [TypedArrays.read,miss];rfl)).trans (congrArg some ret)⟩

def plain (g : Getter) := (descriptor g).push .plain
def array (g : Getter) := (plain g).push .array
def buffer (g : Getter) := (array g).push (.buffer (.live 8))
def underlying (g : Getter) := (buffer g).push (.buffer (.live 8))
def dataView (g : Getter) := (underlying g).push (.dataView (buffer g).next 0 8)

def dataInput (g : Getter) : DataViews.Construction.Input Unit :=
  ⟨true,some (buffer g).next,true,fun h => (DataViews.toIndex (.ofNat 0),h),none,
    fun _ => (underlying g).load⟩

def createData (g : Getter) (p : ObjectId) : DataViews.Construction.Allocate Unit :=
  fun h => (.ok ⟨(underlying g).next,p⟩,h)

structure Four (g : Getter) : Prop where
  selected : Located g
  object : Rejected g (plain g) (descriptor g).next
  list : Rejected g (array g) (plain g).next
  bytes : (buffer g).load (array g).next = .live 8
  block : Rejected g (buffer g) (array g).next
  different : (array g).next ≠ (buffer g).next
  construct : ∀ p, DataViews.Construction.Constructs (dataInput g) (createData g p) ()
    (.ok ⟨⟨(underlying g).next,p⟩,⟨(buffer g).next,0,some 8⟩⟩,())
  present : (dataView g).node (underlying g).next =
    some (.allocated (.dataView (buffer g).next 0 8))
  view : Rejected g (dataView g) (underlying g).next

theorem four {g : Getter} (support : g ≠ .tag) : Four g :=
  ⟨located g,rejected support rfl,rejected support rfl,rfl,rejected support rfl,
    show (bufferId+3 : Nat) ≠ bufferId+4 by decide,
    fun _ => DataViews.Construction.constructs_iff.mp rfl,rfl,rejected support rfl⟩

-- In the prototype projection only targetId and firstId are shared
-- with the slots projection. The prefix stores Object.prototype,
-- %TypedArray%.prototype and the concrete prototype.
def prior (h : TypedArrayBrands.Store) : Heap TypedArrayBrands.Store :=
  ⟨[{prototype:=none}, {prototype:=some 0}, {prototype:=some 1}] ++
    List.replicate (targetId-3) {prototype:=none} ++ [{prototype:=some 2},{prototype:=none},{prototype:=some 0}],h⟩

def later (h : TypedArrayBrands.Store) := (prior h).setNode firstId {prototype:=some targetId}

structure Inherits (l : Layout) (n : Nat) : Prop where
  selected : Located .buffer
  parent : (l.store (.live n)).slots targetId = some l.view
  edge : Prototypes.Change.Applied 0 .object (prior (l.store (.live n)))
    (.object firstId) target (.normal (.object firstId),later (l.store (.live n)))
  linked : (later (l.store (.live n))).node firstId = some {prototype:=some targetId}
  rejected : Rejected .buffer (later (l.store (.live n))).extra firstId

theorem inherited (l : Layout) (n : Nat) : Inherits l n :=
  ⟨located .buffer,rfl,Prototypes.Change.applied rfl,rfl,rejected (by decide) rfl⟩
end JsProof.Test262.TypedGetter
