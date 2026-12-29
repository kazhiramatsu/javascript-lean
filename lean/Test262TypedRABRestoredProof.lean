import Test262TypedRABRestoredBytes
import Test262TypedRABRestoredRead
import ObjectTypedRegionLaws
import ObjectExoticPrimitive

/-!
Execution of the two loop families. The value-observing script writes
indices to one fresh block, shrinks it, attempts another write at every
former index and grows it twice. The membership script never writes.
The diagnostic expression uses the usual string hint and may receive
any implementation-defined native source spelling.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Visits)
open TypedArrayIndex (Snapshot)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrayResize (format)
open IteratorResize (span)
open ForOf.Resize (load scalar conversion)
open Assign (indexKey)

def opening (e : Element) (n bytes : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,0,false,fun h => (.ok 0,h),some fun h => (.ok n,h),fun _ => .live bytes⟩

theorem new_view {n : Nat} {b : Block} {e : Element} (le : Bool)
    (room : n*e.bytes ≤ b.size) :
    TypedArrays.Region.Constructed (opening e n b.size) 1 ()
      (.ok (snap e le n b).record,()) := by
  exact .aligned (start:=0) rfl (Nat.zero_mod _)
    (.supplied (n:=n) rfl rfl (.success rfl (.explicit (by
      change 0 + n*e.bytes ≤ b.size
      rw [Nat.zero_add]
      exact room))))

def Interpolates : Prop :=
  ∀ {S : Type} (ops : Conversion.Operations S) (h : Heap S) i sym method s,
    ops.get h i (.symbol sym) = some (.normal .undef,h) →
    ops.get h i Conversion.toStringKey = some (.normal method,h) →
    ops.callable h method = true →
    ops.call h method (.object i) [] = some (.normal (.primitive (.text s)),h) →
    Conversion.Exotic.run ops sym h (some .string) (.object i) =
      some (.normal (.primitive (.text s)),h)

theorem interpolates : Interpolates := by
  intro S ops h i sym method s absent get callable call
  exact Conversion.Exotic.fromObject_iff.mpr
    (.fallback absent rfl (.immediate (.called get callable call)))

structure Helpers (e : Element) : Prop where
  argument : ∀ (derived : Bool) j, j ≤ 10 →
    IteratorLocate.helper e derived j = some (.primitive (scalar e j))
  exact : ∀ j, j ≤ 10 → (Number.ofNat j).finiteUnits = some (false,j*2^1074)
  number : ∀ j, ForOf.Resize.observed (.primitive (scalar e j)) = some (.ofNat j)
  template : Interpolates

theorem helpers (e : Element) : Helpers e :=
  ⟨fun derived j _ => IteratorLocate.helper_kind e derived j,
   fun _ bound => IteratorLocate.exact_argument bound,
   ForOf.Resize.number_of_scalar e,interpolates⟩

def HasAll (a : Snapshot) (n : Nat) (yes : Bool) : Prop :=
  ∀ i, i < n → ∀ (S : Type) (h : Heap S) fuel,
    TypedArrayIndex.has a h (indexKey i) fuel = some yes

structure Presence (e : Element) (le : Bool) (n m k : Nat) (s t u : Block) : Prop where
  sequence : Sequence e n m k (fresh e n m) s t u
  before : HasAll (snap e le n (fresh e n m)) n true
  during : HasAll (snap e le n s) n false
  again : HasAll (snap e le n t) n true
  final : HasAll (snap e le n u) n true

structure Contents (e : Element) (le : Bool) (n m k v : Nat) (b s t u : Block) : Prop where
  helpers : Helpers e
  argument : v ≤ 10
  initial : SeenAll e le n (fun _ => 0) (fresh e n m)
  writes : Writes e le n (fresh e n m) n b
  before : SeenAll e le n id b
  sequence : Sequence e n m k b s t u
  unavailable : ∀ i, i < n → Observed (snap e le n s) i false .undef
  ignored : ∀ i, i < n → Set e le n i v s s
  again : SeenAll e le n (value k) t
  final : SeenAll e le n (value k) u

variable {n m k v : Nat} {e : Element} {le : Bool} {b : Block}

theorem has_all (small : n ≤ 10) (size : n*e.bytes ≤ b.size) :
    HasAll (snap e le n b) n true :=
  fun _ hi _ h fuel => (read (le:=le) size (Nat.lt_of_lt_of_le hi small) hi h fuel).1

theorem presence (small : n ≤ 10) (cut : k < n) (room : n ≤ m) (e : Element) (le : Bool) :
    ∃ s t u, Presence e le n m k s t u := by
  obtain ⟨s,t,u,a⟩ := sequence (b:=fresh e n m) e cut room rfl
  refine ⟨s,t,u,a,has_all small (Nat.le_refl _),?_,
    has_all small (Nat.le_of_eq a.grow.copied.2.2.1.symm),has_all small ?_⟩
  · exact fun _ hi _ h fuel =>
      (unavailable (le:=le) (a.outside cut) (Nat.lt_of_lt_of_le hi small) h fuel).1
  · rw [a.expand.copied.2.2.1]
    exact Nat.mul_le_mul_right _ room

theorem contents (small : n ≤ 10) (cut : k < n) (room : n ≤ m)
    (digit : v ≤ 10) (e : Element) (le : Bool) :
    ∃ b s t u, Contents e le n m k v b s t u := by
  have live : n*e.bytes ≤ (fresh e n m).size := Nat.le_refl _
  obtain ⟨b,w,size,cap,old⟩ := filled live small (Nat.le_refl _) le
  obtain ⟨s,t,u,a⟩ := sequence e cut room cap
  have saved := restored a small room size old
  exact ⟨b,s,t,u,helpers e,digit,seen live small (fun i _ => allocated e le n m i),
    w,seen (Nat.le_of_eq size.symm) small old,a,
    fun _ hi => unavailable (a.outside cut) (Nat.lt_of_lt_of_le hi small),
    fun _ hi => ignored (a.outside cut) (Nat.lt_of_lt_of_le hi small),saved.1,saved.2⟩
end JsProof.Test262.TypedRABRestored
