import FlowDataViewEvents
import FlowTypedStoragePresence
import FlowTypedCallbackWriteIndexed
import Test262TypedRABRestored

/-! Every numeric property check quantifies over the caller's heap,
fuel and callback. Assignment preserves the capacity and limit but
may change the backing bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRestored
open TypedRABRestored (snap layout state fresh opening value)
open Objects (Heap)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open ForOf.Resize (scalar)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {S : Type} {e : Element} {le live : Bool} {a : Snapshot} {x : Objects.Value}
  {n m k i v : Nat} {b s t u : Block} {f : Nat → Nat} {p : TypedRABRestored.Program}
open TypedStorage (has has_iff Read read_iff)
open TypedWriteComposition (indexed indexed_iff)
open TypedArrayWrite (Primitive)

def Observed (a : Snapshot) (i : Nat) (live : Bool) (x : Objects.Value) : Prop :=
  ∀ {S : Type} (h : Heap S) (fuel : Nat),
    Trace (has a (indexKey i) fuel) h live h ∧
    ∀ call self, Read call a h (indexKey i) self fuel (.normal x) h

theorem observed_iff : Observed a i live x ↔ TypedRABRestored.Observed a i live x :=
  ⟨fun ok _ h fuel => ⟨has_iff.mp (ok h fuel).1,
      fun call self => read_iff.mp ((ok h fuel).2 call self)⟩,
   fun ok _ h fuel => ⟨has_iff.mpr (ok h fuel).1,
      fun call self => read_iff.mpr ((ok h fuel).2 call self)⟩⟩

def HasAll (a : Snapshot) (n : Nat) (yes : Bool) :=
  ∀ i, i < n → ∀ (S : Type) (h : Heap S) fuel, Trace (has a (indexKey i) fuel) h yes h

theorem has_all : HasAll a n live ↔ TypedRABRestored.HasAll a n live :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => has_iff

def SeenAll (e : Element) (le : Bool) (n : Nat) (f : Nat → Nat) (b : Block) :=
  ∀ i, i < n → Observed (snap e le n b) i true (.primitive (scalar e (f i)))

theorem seen_all : SeenAll e le n f b ↔ TypedRABRestored.SeenAll e le n f b :=
  forall_congr' fun _ => forall_congr' fun _ => observed_iff

def Set (e : Element) (le : Bool) (n i v : Nat) (b t : Block) :=
  t.size = b.size ∧ t.maximum = b.maximum ∧
  ∀ {S : Type} (hook : Primitive S) (h : Heap S),
    Trace (indexed hook (layout e le n) (indexKey i) (.primitive (scalar e v)))
      (state b h) (.normal true) (state t h)

theorem set_iff : Set e le n i v b t ↔ TypedRABRestored.Set e le n i v b t :=
  and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun ok _ hook call h => indexed_iff.mp (ok hook h) call,
     fun ok _ hook h => indexed_iff.mpr fun call => ok hook call h⟩)

end JsProof.Test262.ResizeRestored
