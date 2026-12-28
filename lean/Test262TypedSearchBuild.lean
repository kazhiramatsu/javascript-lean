import Test262TypedSearchConvert

/-!
Build each admitted source under the selected mutable factories and
either byte order. The checked cells come from byte stores on the
live typed receiver. A hidden length property is installed on all
three specified objects, but cannot affect the captured slot length.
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

open TypedCallbackLength (Installation Shadow concrete parent)
open DataViews (Bytes)
open TypedCtorNew (made)

def Mode.host (m : Mode) := decide (m = .detach)

def normalized (f : Features) := {f with immutable := false}

def Mode.factories (flags : Features) : Mode → List Factory
  | .direct => flags.direct
  | .all => flags.factories
  | .detach => flags.factories.filter fun f => decide (f ≠ .immutable)

theorem roster {flags : Features} {m : Mode} (off : m = .all → flags.immutable = false) :
    m.factories flags = if m = .direct then [.passthrough]
      else (normalized flags).factories := by
  cases m with
  | direct => exact flags.only_passthrough
  | all =>
    obtain ⟨x,y,z⟩ := flags
    have no : z = false := off rfl
    cases no;rfl
  | detach =>
    obtain ⟨x,y,z⟩ := flags
    cases x <;> cases y <;> cases z <;> rfl

theorem member {flags : Features} {m : Mode} {f : Factory}
    (off : m = .all → flags.immutable = false) (selected : f ∈ m.factories flags) :
    f ∈ (normalized flags).factories := by
  rw [roster off] at selected
  split at selected
  · cases selected with
    | head => exact .head _
    | tail _ none => cases none
  · exact selected

def Data.source : Data → Source
  | .empty => .empty
  | .count n => .count n
  | .list xs => .list true xs

def Data.items (f : Family) : Data → Column
  | .empty => []
  | .count n => List.replicate n (FamilyZero f)
  | .list xs => xs

def Data.factory (f : Factory) : Data → Factory
  | .empty => .passthrough
  | _ => f

theorem Data.corresponds (d : Data) {family : Family} {e : Element}
    (legal : family = .numeric ∨ family = .big) (chosen : family.contains e = true) :
    d.source.cells e = d.items family := by
  cases d with
  | empty | list => rfl
  | count n =>
    have same : TypedSpeciesDestination.zero e = FamilyZero family := by
      rcases legal with rfl|rfl <;> cases e <;> first | rfl | cases chosen
    exact congrArg (List.replicate n) same

theorem Data.prepared {flags : Features} {f : Factory} {d : Data} {e : Element}
    (factory : f ∈ (normalized flags).factories) (ready : d.source.valid e = true) (le : Bool) :
    ∃ mem, Made d.source e (d.factory f) le mem := by
  refine made (flags:=normalized flags) ready (fun _ => rfl) ?_ le
  cases d with
  | empty =>
    change Factory.passthrough ∈ (normalized flags).direct
    rw [Features.only_passthrough]
    exact .head _
  | count | list => exact factory

def LengthEdits (e : Element) :=
  let d := Shadow.data 0
  Installation e d false ∧
  Properties.Applied (concrete e) Assign.lengthKey (d.fields 1)
    ((concrete e).put Assign.lengthKey (d.fields 1).complete) ∧
  ∃ updated, Properties.Applied parent Assign.lengthKey (d.fields 2) updated

theorem installed (e : Element) : LengthEdits e :=
  ⟨TypedCallbackLength.installation e _ _,TypedCallbackLength.chain e _⟩

def physical (d : Data) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) :=
  (d.source.sample e).snapshot e (d.factory f) le mem

variable {d : Data} {e : Element} {f : Factory} {le : Bool} {mem : Bytes} {family : Family}

theorem stored (ready : Made d.source e (d.factory f) le mem)
    (same : d.source.cells e = d.items family) :
    Stored (physical d e f le mem) (d.items family) := by
  rw [← same]
  exact ⟨ready.columns.1,ready.columns.2⟩

def Slot (d : Data) (e : Element) (f : Factory) (host : Bool) (a : Snapshot) :=
  let q := (d.source.sample e).request
  let l := q.layout e (d.factory f)
  let size := q.capacity e
  let cap := TypedArrays.Capacity.live size
  TypedArrays.validate (l.store cap).slots (l.store cap).load target = .normal a.record ∧
    (host = true → TypedArraySetup.Detached l size ∧
      (state a true).record = l.record .detached)

theorem slot (ready : Made d.source e (d.factory f) le mem) (host : Bool) :
    Slot d e f host (physical d e f le mem) :=
  ⟨ready.physical.allocated.validated,fun _ => ⟨TypedArraySetup.detach _ _,rfl⟩⟩
end JsProof.Test262.TypedSearch
