import JModelTypedOtherRoute
import FlowTypedStoragePresence
import FlowTypedColumnPrepare

/-!
Construct each concrete snapshot from a typed write history. Distinguish
not having a property from reading undefined. The absent branch checks
both the own descriptor and property test besides the final Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedOtherViews
open Test262 Objects Test262.TypedOtherSet
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedColumn (image)
open TypedArrayIndexComposition (own own_eq)
variable {e : Element} {le two yes : Bool} {x y : Values.Datum} {a : Snapshot}
  {h : Heap Nat} {k : TypedOtherSet.Index} {fuel : Nat}

def Prepared (e : Element) (le : Bool) (x y : Values.Datum) (two : Bool) (a : Snapshot) :=
  ∃ log, Ends (TypedColumnPlans.prepare (items x two) e .passthrough le) ()
    (items y two,log) () ∧
    a = image true (items x two) e .passthrough le DataViews.Update.word log

theorem prepared_iff : Prepared e le x y two a ↔ Produced e le x y two a :=
  exists_congr fun _ => and_congr TypedColumnPlans.prepared_iff Iff.rfl

def Missing (a : Snapshot) (h : Heap Nat) (key : Key) (fuel : Nat) :=
  Ends (own a h key) () none () ∧ Ends (TypedStorage.has a key fuel) h false h ∧
  ∀ call recv, TypedStorage.Read call a h key recv fuel (.normal .undef) h

theorem missing_iff {key : Key} :
    Missing a h key fuel ↔ TypedArrayIndex.Absent a h key fuel := by
  unfold Missing TypedArrayIndex.Absent Ends
  rw [Flow.Linear.Query.trace,own_eq,TypedStorage.has_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun _ => forall_congr' fun _ => TypedStorage.read_iff))

def Checked (a : Snapshot) (k : TypedOtherSet.Index) (x : Values.Datum) : Bool → Prop
  | false => ∀ h fuel, Missing a h k.key fuel
  | true => ∀ h : Heap Nat, ∀ fuel call recv,
      TypedStorage.Read call a h k.key recv fuel (.normal (.primitive x)) h

theorem checked_iff : Checked a k x yes ↔ TargetCheck a k x yes := by
  constructor
  · cases yes with
    | false => exact fun tested => .absent fun h fuel => missing_iff.mp (tested h fuel)
    | true => exact fun tested => .present fun h fuel call recv =>
        TypedStorage.read_iff.mp (tested h fuel call recv)
  · intro ok
    cases ok with
    | absent miss => exact fun h fuel => missing_iff.mpr (miss h fuel)
    | present found => exact fun h fuel call recv => TypedStorage.read_iff.mpr (found h fuel call recv)

end JsProof.JSCert.Registered.TypedOtherViews
