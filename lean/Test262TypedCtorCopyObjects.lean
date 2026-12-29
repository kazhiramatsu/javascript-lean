import Test262TypedCtorCopySource

/-!
Typed receiver and backing-store projections. Donor and result retain
distinct object IDs in the same projected graph. Model the writable
inherited constructor property on ArrayBuffer.prototype separately from
the ordinary typed-array constructor inheritance relation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

open TypedCtorNew (World fresh parent root)
open TypedArrays.Copy (target plan)
open SpeciesConstructor (ctorKey)
open TypedSpecies (symbol)

def body (src e : Element) := ((parent e).allocate (fresh src)).2
def complete (src e : Element) := ((body src e).allocate (fresh e)).2

theorem donorPosition (src e : Element) :
    ((parent e).allocate (fresh src)).1 = targetId := TypedCtorNew.placed e

theorem resultPosition (src e : Element) :
    ((body src e).allocate (fresh e)).1 = destination := by
  change ((parent e).nodes ++ [fresh src]).length = _
  rw [List.length_append]
  exact congrArg (·+1) (donorPosition src e)

structure Visible (src e : Element) (n : Nat) (le : Bool) (bytes : Bytes) : Prop where
  donor : (complete src e).node targetId = some (fresh src)
  newId : (body src e).node destination = none
  proto : ∀ realm, Lineage.objectGet realm (complete src e) (.object destination) =
    some (.normal (.object (address .prototype e)),complete src e)
  ctor : ∀ call : Calls Unit,
    TypedArrayIndex.fetch call (Snapshot.mk (target e n destination) le bytes)
      (complete src e) ctorKey (.object destination) 2 =
    some (.normal (.object (address .constructor e)),complete src e)

theorem visible (src e : Element) (n : Nat) (le : Bool) (bytes : Bytes) :
    Visible src e n le bytes := by
  have donor := (parent e).node_allocate (fresh src)
  rw [donorPosition] at donor
  have free := (body src e).allocate_fresh (fresh e)
  have node := (body src e).node_allocate (fresh e)
  rw [resultPosition] at free node
  have holder : (parent e).node (address .prototype e) = some (root e) :=
    Heap.node_setNode (show TypedCtorNew.raw.node (address .prototype e) = some {} from
      by cases e <;> rfl) _
  have inherited := Heap.allocate_preserves (Heap.allocate_preserves holder (fresh src)) (fresh e)
  refine ⟨Heap.allocate_preserves donor _,free,?_,?_⟩
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,node,rfl⟩
  · intro call
    rw [TypedArrayIndex.ordinary_fetch TypedSpecies.ordinary.1]
    apply get_iff.mp
    exact ⟨_,.parent node rfl rfl (.own inherited
      (TypedArrayFamily.own_key e .prototype (.named "constructor"))),
      .data (w:=true) (e:=false) (c:=true)⟩

-- The compact ordinary buffer graph uses 0 and 5 for the two distinct
-- buffer identities. 1 is ArrayBuffer.prototype, 2 the ordinary object
-- assigned to the donor's constructor, 3 Object.prototype, 4 ArrayBuffer.
def buffer : Object := {prototype:=some 1}
def base : Object :=
  {prototype:=some 3,properties:=[(ctorKey,.data (.object 4) true false true)]}
def holder : Object := {prototype:=some 3}
def initial : World := ⟨[buffer,base,holder,{},{}],()⟩
def stored := initial.setNode 0 (buffer.put ctorKey (.fresh (.object 2)))
def slot (isNull : Bool) : V := if isNull then .primitive .null else .undef
def altered (isNull : Bool) := stored.setNode 2 (holder.put symbol (.fresh (slot isNull)))

def Installed (isNull : Bool) :=
  ∀ call : Calls Unit,
    set call initial 0 ctorKey (.object 2) (.object 0) 2 = some (.normal true,stored) ∧
    set call stored 2 symbol (slot isNull) (.object 2) 2 = some (.normal true,altered isNull) ∧
    get call (altered isNull) 0 ctorKey (.object 0) 1 =
      some (.normal (.object 2),altered isNull) ∧
    get call (altered isNull) 2 symbol (.object 2) 1 =
      some (.normal (slot isNull),altered isNull)

theorem installed (isNull : Bool) : Installed isNull :=
  fun _ => ⟨rfl,rfl,rfl,rfl⟩

-- The plan has access to the typed witness only. On normal completion,
-- allocate a fresh buffer with the intrinsic prototype in the current
-- property graph. On failure, no new buffer is *returned* to JS.
def makeBuffer (w : Witness) (e : Element) (h : World) : Option (ObjectId × World) :=
  match TypedArrays.Copy.Route.reply e destination (plan w e) with
  | .normal _ => some (h.allocate buffer)
  | _ => none

theorem independent {w : Witness} {e : Element} {n : Nat}
    (ready : Initialized e (.copy w) (TypedArrays.Copy.geometry n)) (h : World) :
    makeBuffer w e h = some (h.allocate buffer) := by
  rw [makeBuffer,(TypedArrays.Copy.returned ready destination).1]

def DefaultBuffer (isNull : Bool) (w : Witness) (e : Element) : Prop :=
  Installed isNull ∧ ∃ i t, makeBuffer w e (altered isNull) = some (i,t) ∧
    i ≠ 0 ∧ (altered isNull).node i = none ∧ t.node i = some buffer ∧
    ∀ realm, Lineage.objectGet realm t (.object i) = some (.normal (.object 1),t)

theorem defaultBuffer (isNull : Bool) {w : Witness} {e : Element} {n : Nat}
    (ready : Initialized e (.copy w) (TypedArrays.Copy.geometry n)) :
    DefaultBuffer isNull w e :=
  ⟨installed isNull,_,_,independent ready _,(by decide : (5:Nat) ≠ 0),
    (altered isNull).allocate_fresh buffer,(altered isNull).node_allocate buffer,fun _ => rfl⟩
end JsProof.Test262.TypedCtorCopy
