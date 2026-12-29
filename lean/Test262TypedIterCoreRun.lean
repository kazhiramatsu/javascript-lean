import Test262TypedIterCoreRead
import Test262IteratorIndexedSetup

/-!
ECMA-262 (2025) §§23.2.3.7, .19, .35. Validation is on the
typed-array object, not Array.prototype. The iterator and result heap
are a separate projection in which we rename only the view identity.
The byte addresses and all indexed values are unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories)
open TypedArrayStates (Layout)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Prepared)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedSpecies (Input)
open TypedWindow (Roster roster)
open TypedRange (Lookup)
open TypedArrayBrands (Entry resolve)
open TypedArrays.Iter (Row Matches Trace Extends)
open Iteration.Indexed (Cells)

open IteratorIndexed (initial install base layout inherited reference parent)
open IteratorObjects (nextKey)
open StringScripts (World proto getter)
open TypedArrays.Iter (rows)

def method : IterKind → Entry
  | .key => ⟨17,.prototype,"keys",0,.validate⟩
  | .value => ⟨32,.prototype,"values",0,.validate⟩
  | .entry => ⟨5,.prototype,"entries",0,.validate⟩

theorem lookup (k : IterKind) (l : Layout) (cap : TypedArrays.Capacity) :
    Lookup (method k).key (method k) l cap := by
  have found : resolve .prototype (method k).key = some (method k) := by cases k <;> rfl
  exact ⟨(TypedArrayStates.inherited_method found l cap []).1,
    fun xs => by
      have hit := (TypedArrayStates.inherited_method found l cap xs).2
      rw [show (method k).route = .validate by cases k <;> rfl] at hit
      exact hit⟩

-- The optional reference iterator, its source and the fresh target
-- remain live during Object.getPrototypeOf on the second iterator.
def literal := initial.allocate (Arrays.build (some IteratorIndexed.arrayProto) 0 [])
def refState := install literal.2 literal.1 .value

def start (h : World) (k : IterKind) :=
  let (a,t) := h.allocate {}
  install t a k

def SameParent (k : IterKind) :=
  let h := refState.active.heap
  let s := start h k
  reference initial = some (base.owner,h) ∧
  h.node s.src = none ∧
  s.active.heap.node refState.id = some (proto base.owner) ∧
  s.active.heap.node s.id = some (proto base.owner) ∧
  s.id ≠ refState.id ∧
  parent s.active.heap s.id = some (base.owner,s.active.heap)

theorem same_parent (k : IterKind) : SameParent k :=
  ⟨rfl,rfl,rfl,rfl,by change (start refState.active.heap .key).id ≠ refState.id; decide,rfl⟩

def Next (i : ObjectId) (h : World) :=
  Get getter h i nextKey (.object i) 2 (.normal (.object base.nextId),h)

theorem access (k : IterKind) (t : World) (keep : Extends (start initial k).active.heap t) :
    Next (start initial k).id t :=
  ⟨_,.parent (keep _ (proto base.owner) rfl) rfl rfl
    (.own (d:=BoxedBrand.link base.nextId) (keep _ base.holder rfl) rfl),.data⟩

def projected (a : Snapshot) (k : IterKind) : Witness :=
  {a.record with id := (start initial k).src}

def bytes (a : Snapshot) : Cells := fun i => some (a.value i)

theorem cells {xs : Column} {a : Snapshot} {i : Nat}
    (ok : ∀ j x, atIndex xs j = some x → a.value (i+j) = .primitive x) :
    Matches (bytes a) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨congrArg some (ok 0 x rfl),ih ?_⟩
    intro j y hit
    rw [Nat.add_assoc,Nat.add_comm 1 j]
    exact ok (j+1) y hit

def Collected (a : Snapshot) (k : IterKind) (xs : Column) (expected : List Row) :=
  let s := start initial k
  let w := projected a k
  TypedRange.Indexed w a.little a.bytes xs ∧
  s.active.heap.node s.id = some (proto base.owner) ∧
  IteratorObjects.accepts s.id (.object s.id) = true ∧
  ∃ t, Trace (Next s.id) layout w (bytes a) s.active expected t

theorem collected {src : Input} {e : Element} {f : Factory} {le : Bool} {mem : Bytes}
    (k : IterKind) (small : src.cells.length ≤ 10)
    (prepared : Prepared src.sample e f le mem) :
    Collected (src.sample.snapshot e f le mem) k src.cells (rows k 0 src.cells) := by
  let a := src.sample.snapshot e f le mem
  have size : (projected a k).length = some src.cells.length := prepared.length
  refine ⟨TypedRange.indexed size small (fun i x hit => prepared.liveValue rfl i hit),
    rfl,IteratorObjects.accepts_iff.mpr rfl,?_⟩
  have memory : Matches (bytes a) 0 src.cells := cells (fun j x hit => by
    rw [Nat.zero_add]
    exact prepared.liveValue rfl j hit)
  have len : (projected a k).length = some (0 + src.cells.length) := by
    rw [Nat.zero_add];exact size
  have bound : 0 + src.cells.length ≤ ArraySearch.limit := by
    rw [Nat.zero_add];exact Nat.le_trans small (by decide)
  exact TypedArrays.Iter.traversed (w:=(start initial k).active) (wt:=projected a k)
    src.cells (access k) rfl len bound memory
end JsProof.Test262.TypedIterCore
