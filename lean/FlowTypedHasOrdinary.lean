import FlowTypedHasDispatch
import FlowClassOrdinarySet

/-! An ordinary prototype really does contain the numeric-looking
property. Lookup on the typed receiver still reports false for it.
Verify both lookups on the same polluted heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open Flow.OrdinaryAccess (lookup lookup_iff set set_iff)
open TypedIntrinsic (dispatch dispatches)
variable {i : ObjectId} {k : Key} {v : V} {b : Bool}

def Put (h : H) (i : ObjectId) (k : Key) (v : V) (t : H) :=
  ∀ fn, Trace (set (dispatch fn) i k v (.object i) 4) h (.normal true) t

theorem put_iff : Put h i k v t ↔ TypedHas.Put h i k v t := by
  refine forall_congr' fun fn => ?_
  rw [Trace,Flow.VM.execution_iff,set_iff (dispatches fn),Objects.set_iff]

def Searched (h : H) (k : Key) (hit : Option Objects.Found) :=
  Trace (Flow.OrdinaryAccess.lookup 0 k 4) h hit h

theorem searched_iff {hit : Option Objects.Found} :
    Searched h k hit ↔ Objects.search h 0 k 4 = some hit := by
  rw [Searched,Trace,Flow.VM.execution_iff,lookup_iff]
  dsimp only
  cases Objects.search h 0 k 4 with
  | none => exact ⟨fun no => (nomatch no),fun no => (nomatch no)⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def Reachable (a : Snapshot) (k : Key) (b : Bool) :=
  Classified k .ordinary ∧
  (∃ hit, Searched installed k hit ∧ hit.isSome = b) ∧
  Trace (TypedStorage.has a k 4) installed b installed

theorem reachable_iff : Reachable a k b ↔ inherited a k b :=
  ⟨fun ⟨c,⟨i,r,e⟩,act⟩ => ⟨c,⟨i,Objects.search_iff.mpr (searched_iff.mp r),e⟩,
      TypedStorage.has_iff.mp act⟩,
    fun ⟨c,⟨i,r,e⟩,act⟩ => ⟨c,⟨i,searched_iff.mpr (Objects.search_iff.mp r),e⟩,
      TypedStorage.has_iff.mpr act⟩⟩

structure Pollution (a : Snapshot) : Prop where
  sharedWrite : Put start 2 foo val first
  numericWrite : Put first 2 high (flag true) polluted
  newCtor : Put polluted 1 bar val installed
  laterFactory : Put installed 1 bar val installed
  subarray : Reachable a sub true
  goodFoo : Reachable a foo true
  goodBar : Reachable a bar true
  missing : Reachable a (key "baz") false
  skipped : Searched installed high (some ⟨2,.fresh (flag true)⟩)
  highIndex : Trace (TypedStorage.has a high 4) installed false installed

theorem pollution_iff : Pollution a ↔ Inherits a :=
  ⟨fun ok => ⟨put_iff.mp ok.sharedWrite,put_iff.mp ok.numericWrite,put_iff.mp ok.newCtor,
      put_iff.mp ok.laterFactory,reachable_iff.mp ok.subarray,reachable_iff.mp ok.goodFoo,
      reachable_iff.mp ok.goodBar,reachable_iff.mp ok.missing,searched_iff.mp ok.skipped,
      TypedStorage.has_iff.mp ok.highIndex⟩,
    fun ok => ⟨put_iff.mpr ok.sharedWrite,put_iff.mpr ok.numericWrite,put_iff.mpr ok.newCtor,
      put_iff.mpr ok.laterFactory,reachable_iff.mpr ok.subarray,reachable_iff.mpr ok.goodFoo,
      reachable_iff.mpr ok.goodBar,reachable_iff.mpr ok.missing,searched_iff.mpr ok.skipped,
      TypedStorage.has_iff.mpr ok.highIndex⟩⟩

end JsProof.Test262.TypedHasComposition
