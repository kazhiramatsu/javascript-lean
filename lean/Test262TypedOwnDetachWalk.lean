import ObjectForInSilent
import ObjectTypedOwnKeys
import Test262TypedGetterObserve
import Test262TypedArrayIndexSearch

/-!
ECMA-262 §10.4.5.8 and EnumerateObjectProperties. A fresh detached
receiver has no ordinary properties. Its entire prototype chain can
contain hidden strings and symbols in any order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified)
open TypedArraySetup (Request Built Detached)
open TypedArrayStates (Layout)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish increment nat)
open TypedGetter (Small)

open JsProof.Objects.ForIn (Silent Walk Body)
open TypedArrays.Keys (plan)

theorem no_keys (w : Witness) (proto : Option ObjectId) :
    (plan {w with capacity := .detached} {prototype := proto}).expand = [] := rfl

theorem no_fields {S : Type} (w : Witness) (h : Heap S) (le : Bool) (bytes : DataViews.Bytes)
    {proto : Option ObjectId} (node : h.node w.id = some {prototype:=proto})
    {k : Key} {route : TypedArrayIndex.Route} (tag : Classified k route) :
    TypedArrayIndex.inspect ⟨{w with capacity:=.detached},le,bytes⟩ h k = some none := by
  apply TypedArrayIndex.own_iff.mpr
  cases route with
  | numeric n => exact .numeric tag
  | ordinary => exact .ordinary (o:={prototype:=proto}) tag node

theorem empty {S : Type} (w : Witness) (h : Heap S) {proto : Option ObjectId}
    (node : h.node w.id = some {prototype:=proto}) (hidden : Silent h proto)
    (body : Body S) :
    (plan {w with capacity:=.detached} {prototype:=proto}).expand = [] ∧
    Walk body h (Objects.ForIn.start w.id) [] h := by
  have silent : Silent h (some w.id) :=
    .link node (by intro name d found;cases found) hidden
  exact ⟨no_keys _ _,silent.no_visits body⟩

def Bare (l : Layout) (n : Nat) :=
  ∀ (S : Type) (h : Heap S) (proto : Option ObjectId),
    let w := l.record (.live n)
    h.node w.id = some {prototype:=proto} → Silent h proto →
      (plan (l.record .detached) {prototype:=proto}).expand = [] ∧
      (∀ le bytes k route, Classified k route →
        TypedArrayIndex.inspect ⟨l.record .detached,le,bytes⟩ h k = some none) ∧
      (∀ body, Walk body h (Objects.ForIn.start w.id) [] h)

theorem bare (l : Layout) (n : Nat) : Bare l n := by
  intro S h proto w node quiet
  exact ⟨no_keys w _,fun le data _ _ tag => no_fields w h le data node tag,
    fun body => (empty w h node quiet body).2⟩

def count : Body Nat := fun _ h => some {h with extra:=h.extra+1}

def projection : Heap Nat := ⟨[
  {prototype:=some 1},
  {prototype:=some 2,properties:=[(key "BYTES_PER_ELEMENT",.data (num 1) false false false)]},
  {prototype:=some 3,properties:=[(key "length",.accessor (some 4) none false true)]},
  {properties:=[(key "toString",.data (.object 5) true false true)]},
  {},{}],0⟩

-- Intrinsic functions are projected to descriptors only. Their values
-- cannot affect the walk. Show a concrete run in addition to Bare.
theorem projected :
    Walk count projection (Objects.ForIn.start 0) [] projection ∧ projection.extra = 0 :=
  ⟨Objects.ForIn.sound (fuel:=12) rfl,rfl⟩
end JsProof.Test262.TypedOwnDetach
