import Test262TypedCallbackMachine
import Test262TypedArrayLinks

/-!
The private iteration value is derived from the bytes installed by
the constructor helper. Every method dispatch follows the actual
concrete prototype and the common %TypedArray% prototype. Default
species selection retains the constructor and a distinct result buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)

open TypedArrayBrands (Entry resolve)
open TypedArrayFamily (inherited address projection shared own_key holder_node)
open TypedArrayStates (Layout bufferId)

def slot : Method → Nat
  | .every => 6 | .filter => 8 | .find => 9 | .findIndex => 10
  | .findLast => 11 | .findLastIndex => 12 | .forEach => 13
  | .map => 19 | .reduce => 20 | .reduceRight => 21 | .someOf => 25

def name : Method → String
  | .every => "every" | .filter => "filter" | .find => "find" | .findIndex => "findIndex"
  | .findLast => "findLast" | .findLastIndex => "findLastIndex" | .forEach => "forEach"
  | .map => "map" | .reduce => "reduce" | .reduceRight => "reduceRight" | .someOf => "some"

def entry (m : Method) : Entry := ⟨slot m,.prototype,name m,1,.validate⟩

theorem found (m : Method) : resolve .prototype (name m) = some (entry m) := by
  cases m <;> rfl

def Inherited (l : Layout) (m : Method) :=
  let h := projection l.kind .prototype (.named (name m))
  let k := TypedArrayProperties.propertyKey (.named (name m))
  ∀ fallback : Calls Unit, Get fallback h (address .prototype l.kind) k target 2
      (.normal (.object (entry m).id),h)

theorem lookup (l : Layout) (m : Method) : Inherited l m :=
  (TypedArrayStates.inherited_method (found m) l (.live 0) []).1

def Species (l : Layout) (cap : TypedArrays.Capacity) : Prop :=
  let h := projection l.kind .prototype (.named "constructor")
  let proto := projection l.kind .constructor .species
  let ctor := Objects.Value.object (address .constructor l.kind)
  ∀ fallback : Calls Unit,
    Get fallback h (address .prototype l.kind) (TypedArrayProperties.propertyKey
      (.named "constructor")) target 1 (.normal ctor,h) ∧
    Get (TypedArrayInstances.dispatch (l.store cap) fallback) proto
      (address .constructor l.kind) (TypedArrayProperties.propertyKey .species)
      ctor 2 (.normal ctor,proto)

theorem identity (l : Layout) (cap : TypedArrays.Capacity) : Species l cap := by
  intro fallback
  let proto := projection l.kind .constructor .species
  let ctor := Objects.Value.object (address .constructor l.kind)
  constructor
  · refine ⟨_,.own (holder_node _ _ _) ?_,.data (w:=true) (e:=false) (c:=true)⟩
    rw [own_key]
    rfl
  · have present : shared .constructor .species =
        some (.accessor (some 5) none false true) := rfl
    have located := inherited (key:=.species) rfl present l.kind
    have called : TypedArrayInstances.dispatch (l.store cap) fallback 5 ctor [] proto =
        (.normal ctor,proto) := rfl
    exact ⟨_,located,called ▸ Objects.Read.getter⟩

def fresh (k : Element) (n : Nat) : TypedArrays.Witness :=
  ⟨sinkId,⟨k,sinkId+1,0,some n⟩,.live (n*k.bytes)⟩

structure Realized (k : Element) (little : Bool) (xs : Column) : Prop where
  fits : xs.length ≤ 4096
  own : (fresh k xs.length).id ≠ targetId ∧ (fresh k xs.length).view.buffer ≠ bufferId
  length : (fresh k xs.length).length = some xs.length
  cells : ∃ mem, TypedArrayIndex.Filled (fresh k xs.length) little 0 xs DataViews.zeros mem

def Target.Real (k : Element) (little : Bool) : Target → Prop
  | .none => True
  | .before xs | .after xs => Realized k little xs

variable {k : Element} {little half : Bool} {f : Factory} {fam : Family} {xs : Column}
  {p : Program} {c : Call} {strict : Bool} {t : Target}

theorem realize (ok : (column fam xs).check = true) (member : k ∈ fam.elements half)
    (le : Bool) : Realized k le xs := by
  have included := ((fam.admitted k half).mp member).1
  have available := (fam.admitted k true).mpr ⟨included,.inl rfl⟩
  have check := (Values.checked_all _ _).mp (Bool.and_eq_true_iff.mp ok).2 k available
  obtain ⟨size,exact⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp size).1,
    ⟨show sinkId ≠ targetId by decide, show sinkId+1 ≠ bufferId by decide⟩,?_,TypedArrayIndex.fill exact le _ _⟩
  have fits : (fresh k xs.length).view.Fits (xs.length*k.bytes) :=
    (TypedArrays.fixed_iff (count:=xs.length) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))
  exact TypedArrays.live_length fits

theorem built (ok : t.checked fam = true) (member : k ∈ fam.elements half)
    (le : Bool) : t.Real k le := by
  cases t with
  | none => exact True.intro
  | before | after => exact realize ok member le

theorem readback {mem : DataViews.Bytes}
    (ready : Prepared p.sample k f little mem)
    (i : Nat) (valid : i < p.cells.length) :
    (machine p strict c).hooks.get h i = some ((p.sample.snapshot k f little mem).value i) := by
  obtain ⟨x,atI⟩ := TypedArrayIndex.in_range.mpr valid
  change original p.cells i = _
  rw [ready.liveValue rfl i atI,original,atI]
  rfl
end JsProof.Test262.TypedCallback
