import FlowTypedArrayConversionCell
import FlowTypedArrayConcreteGetter
import Test262TypedArrayConversionIntrinsic

/-! Allocate the typed view through its intrinsic constructor. When
retrieving methods keep the distinction between the prototype where
lookup starts and the concrete receiver passed to an accessor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}
open TypedArrayFamily (address projection)
open TypedArrayBrands (resolve)
open TypedArrayProperties (propertyKey)
open Flow.Linear (isolate isolate_iff fetch_runs)

def fallback : Objects.Calls Unit := fun _ _ _ heap => (.typeError,heap)

def alloc (d : Device) : Code Bytes Unit :=
  (isolate d.prior (TypedArrayConcreteComposition.create fallback (element d.field) d.count)).bind
    fun _ => require (0 < d.count ∧ (d.shared = true → d.array.size = 4)) (.done ())

theorem alloc_iff : Runs machine (alloc d) s () t ↔ Live d ∧ s = t := by
  rw [alloc,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,_⟩,_,created,checks⟩
    obtain ⟨create,rfl⟩ := isolate_iff.mp created
    obtain ⟨⟨nonempty,size⟩,done⟩ := require_iff.mp checks
    cases done
    exact ⟨⟨(TypedArrayConcreteComposition.create_iff.mp create).1,nonempty,size⟩,rfl⟩
  · rintro ⟨live,rfl⟩
    exact ⟨((),_),_,isolate_iff.mpr
      ⟨TypedArrayConcreteComposition.create_iff.mpr ⟨live.constructorOK,rfl⟩,rfl⟩,
      require_iff.mpr ⟨⟨live.nonempty,live.size⟩,.done⟩⟩

def readObject (heap : Objects.Heap Unit)
    (fire : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty)
    (addr : Nat) (key : Objects.Key) (receiver fuel target : Nat) : Code Bytes Unit :=
  (isolate heap (Flow.OrdinaryAccess.get fire addr key (.object receiver) fuel)).bind fun pair =>
    require (pair.1 = .normal (.object target)) (.done ())

theorem found {heap : Objects.Heap Unit}
    {fire : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty}
    {addr receiver fuel target : Nat} {key : Objects.Key} {call : Objects.Calls Unit}
    (link : Flow.OrdinaryAccess.Dispatches machine fire call)
    (get : Objects.Get call heap addr key (.object receiver) fuel (.normal (.object target),heap)) :
    Runs machine (readObject heap fire addr key receiver fuel target) s () t ↔ s = t := by
  rw [readObject,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,create,checks⟩
    have done := (require_iff.mp checks).2
    cases done
    exact (isolate_iff.mp create).2
  · rintro rfl
    refine ⟨(.normal (.object target),heap),_,isolate_iff.mpr ⟨?_,rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩
    rw [Flow.OrdinaryAccess.get_iff link]
    exact Objects.get_iff.mp get

def lookup (d : Device) (name : String) : Code Bytes Unit :=
  let kind := element d.field
  fetch (resolve .prototype name) fun e =>
    require (d.after.callable (.object e.id) = true) <|
      readObject (projection kind .prototype (.named name)) (TypedIntrinsic.dispatch fallback)
        (address .prototype kind) (propertyKey (.named name)) d.array.id 2 e.id

theorem lookup_iff {name : String} :
    Runs machine (lookup d name) s () t ↔ Method d name ∧ s = t := by
  rw [lookup]
  dsimp only
  rw [fetch_runs]
  constructor
  · rintro ⟨e,entry,ok⟩
    have m := method d entry
    obtain ⟨_,other,_,read⟩ := m
    cases Option.some.inj (entry.symm.trans other)
    exact ⟨method d entry,(found (TypedIntrinsic.dispatches fallback) (read fallback)).mp
      (require_iff.mp ok).2⟩
  · rintro ⟨⟨e,entry,callable,read⟩,eq⟩
    exact ⟨e,entry,require_iff.mpr ⟨callable,
      (found (TypedIntrinsic.dispatches fallback) (read fallback)).mpr eq⟩⟩

def speciesLookup (d : Device) : Code Bytes Unit :=
  let kind := element d.field
  let ctor := address .constructor kind
  (readObject (projection kind .prototype (.named "constructor")) (TypedIntrinsic.dispatch fallback)
    (address .prototype kind) (propertyKey (.named "constructor")) d.array.id 1 ctor).bind fun _ =>
  readObject (projection kind .constructor .species)
    (TypedArrayConcreteComposition.perform d.after fallback) ctor (propertyKey .species) ctor 2 ctor

theorem species_iff :
    Runs machine (speciesLookup d) s () t ↔ Species d ∧ s = t := by
  rw [speciesLookup]
  dsimp only
  rw [Runs.bind_iff]
  obtain ⟨proto,getter⟩ := species d fallback
  constructor
  · rintro ⟨⟨⟩,mid,a,b⟩
    exact ⟨species d,((found (TypedIntrinsic.dispatches fallback) proto).mp a).trans
      ((found (TypedArrayConcreteComposition.dispatch d.after fallback) getter).mp b)⟩
  · rintro ⟨_,rfl⟩
    exact ⟨(),s,(found (TypedIntrinsic.dispatches fallback) proto).mpr rfl,
      (found (TypedArrayConcreteComposition.dispatch d.after fallback) getter).mpr rfl⟩

end JsProof.Test262.TypedArrayConversionComposition
