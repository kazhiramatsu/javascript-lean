import Test262TypedSearchKey

/-!
Refine compact column reads by actual canonical integer-indexed
HasProperty and Get. The proof works with arbitrary ordinary receiver
properties, lookup depth and getter dispatch. The typed reads on both
live and detached receivers cannot consult an inherited numeric key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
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

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

open TypedArrays.Search (Read)
open ArraySearch (probe Ops)
open TypedArrayIndex (present detached_absent)
open TypedCallback (original)

variable {S : Type}

def indexed (a : Snapshot) (getter : Calls S) (fuel : Nat) : Ops S where
  box := fun _ _ => none
  get h i k := fetch getter a h k (.object i) fuel
  has h _ k := (has a h k fuel).map fun yes => (.normal yes,h)
  convert := fun _ _ => none

def state (a : Snapshot) (gone : Bool) : Snapshot :=
  if gone then {a with record := {a.record with capacity := .detached}} else a

def cells (xs : Column) (gone : Bool) : Read :=
  if gone then fun _ => none else original xs

def backing (a : Snapshot) (getter : Calls S) (h : Heap S) (fuel : Nat) : Backing Bool S :=
  ⟨fun gone => indexed (state a gone) getter fuel,fun _ => h,a.record.id⟩

structure Stored (a : Snapshot) (xs : Column) : Prop where
  size : a.record.length = some xs.length
  reads : ∀ i x, atIndex xs i = some x → a.value i = .primitive x

variable {a : Snapshot} {xs : Column} {i : Nat} {m : Method}

theorem got (ok : Stored a xs) (idx : i < xs.length) (tag : KeyProof i)
    (get : Calls S) (h : Heap S) (fuel : Nat) :
    probe (indexed a get fuel) m h a.record.id i =
      some (.normal (observe m (cells xs false) i),h) := by
  obtain ⟨x,value⟩ := TypedArrayIndex.in_range.mpr idx
  have valid := tag.valid a.record _ ok.size idx
  obtain ⟨_,existsKey,read⟩ := present (a:=a) tag.canonical valid h fuel
  have found : (indexed a get fuel).has h a.record.id (Assign.indexKey i) =
      some (.normal true,h) := by
    change (has a h (Assign.indexKey i) fuel).map _ = _
    rw [existsKey]
    rfl
  have valueAt : ArraySearch.read (indexed a get fuel) h a.record.id (Assign.indexKey i) =
      some (.normal (some (.primitive x)),h) := by
    change (fetch get a h _ _ fuel).map _ = _
    rw [read,ok.reads i x value]
    rfl
  have cell : observe m (cells xs false) i = some (.primitive x) := by
    change observe m (original xs) i = _
    rw [observe,original,value]
    rfl
  rw [cell]
  cases m with
  | includes => exact valueAt
  | _ => rw [ArraySearch.present (by decide) found];exact valueAt

theorem lost (a : Snapshot) (xs : Column) (tag : KeyProof i)
    (get : Calls S) (h : Heap S) (fuel : Nat) :
    probe (indexed (state a true) get fuel) m h a.record.id i =
      some (.normal (observe m (cells xs true) i),h) := by
  obtain ⟨_,absent,read⟩ := detached_absent (a:=state a true) tag.canonical rfl h fuel
  have missing : (indexed (state a true) get fuel).has h a.record.id (Assign.indexKey i) =
      some (.normal false,h) := by
    change (has (state a true) h _ fuel).map _ = _
    rw [absent]
    rfl
  cases m with
  | includes =>
    change (fetch get (state a true) h _ _ fuel).map _ = _
    rw [read]
    rfl
  | _ => exact ArraySearch.missing (by decide) missing

def compact (w : Window) := decide (w.count = 0 ∨ w.length ≤ 10)

theorem stable (ok : Stored a xs) (p : Input Bool) (w : Window)
    (size : w.length = xs.length) (small : compact w = true)
    (gone : Bool) (get : Calls S) (h : Heap S) (fuel : Nat) :
    SnapshotOf ((backing a get h fuel).query p gone w) h (cells xs gone) := by
  intro pos active
  change pos < w.count at active
  have valid := ArraySearch.Window.within active
  have short : w.length ≤ 10 :=
    (of_decide_eq_true small).resolve_left (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) active))
  have tag := key_proof (Nat.lt_of_lt_of_le valid short)
  rw [size] at valid
  cases gone with
  | true => exact lost a xs tag get h fuel
  | false => exact got ok valid tag get h fuel
end JsProof.Test262.TypedSearch
