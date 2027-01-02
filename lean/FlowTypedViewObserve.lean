import FlowTypedViewSequence
import FlowTypedStoragePresence
import Test262TypedViewObserve

/-! Reading the expected array verifies each canonical key, its bounds,
the descriptor decoded from bytes, and its numeric result. A numeric
read is independent of every prototype and getter in the caller heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open TypedArrayIndex (Snapshot locate valid_iff route classified_iff)
open TypedArrayIndexComposition (descriptor descriptor_eq own own_eq)
open TypedViewObserve (Loaded Collected Observed)
open Objects.Assign (indexKey)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
open TypedSetStoreComposition (assertResult assert_iff)
variable {a : Snapshot} {xs : List Nat}
open Objects (Heap Calls Key Descriptor)
variable {key : Key} {d : Option Descriptor}

def Independent (a : Snapshot) (key : Key) (d : Option Descriptor) :=
  ∀ (S : Type) (h : Heap S) (fuel : Nat) (call : Calls S) (this : Objects.Value),
    Trace (own a h key) () d () ∧ Trace (TypedStorage.has a key fuel) h d.isSome h ∧
    ∃ v, TypedArrayIndex.observed .read d = some v ∧
      TypedStorage.Read call a h key this fuel (.normal v) h

theorem independent_iff : Independent a key d ↔ TypedArrayIndex.NoLookup a key d := by
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
      and_congr ?_ (and_congr TypedStorage.has_iff (exists_congr fun _ =>
        and_congr Iff.rfl TypedStorage.read_iff))
  rw [Trace,Flow.Linear.Query.trace,own_eq]

def load (a : Snapshot) (i v : Nat) : Code Unit Unit :=
  (expect (route (indexKey i) = some (.numeric (.ofNat i)))).bind fun _ =>
    (expect (TypedArrayIndex.locate a.record (.ofNat i) = .hit i)).bind fun _ =>
      (assertResult (descriptor a (.ofNat i)) (some (.fresh (a.value i)))).bind fun _ =>
        expect (ForOf.Resize.observed (a.value i) = some (.ofNat v))

theorem loaded_iff : Trace (load a i v) () () () ↔ Loaded a i v := by
  rw [load,followed,expect_iff,classified_iff,followed,expect_iff,valid_iff,followed,
    assert_iff,expect_iff,Trace,Flow.Linear.Query.trace,descriptor_eq,Option.some.injEq]
  exact ⟨fun ⟨tag,bounds,fetched,result⟩ =>
    ⟨tag,bounds,fetched,TypedArrayIndex.no_lookup tag a,result⟩,
    fun ok => ⟨ok.canonical,ok.valid,ok.fetched,ok.result⟩⟩

theorem direct (ran : Trace (load a i v) () () ()) :
    Independent a (indexKey i) (a.descriptor (.ofNat i)) :=
  independent_iff.mpr (loaded_iff.mp ran).direct

def collect (a : Snapshot) : Nat → List Nat → Code Unit Unit
  | _,[] => .done ()
  | i,v::xs => (load a i v).bind fun _ => collect a (i+1) xs

theorem collected_iff : Trace (collect a i xs) () () () ↔ Collected a i xs := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .nil,fun _ => .refl⟩
  | cons v xs ih =>
    rw [collect,followed,loaded_iff,ih]
    exact ⟨fun ⟨x,xs⟩ => .more x xs,fun ok => by cases ok; exact ⟨by assumption,by assumption⟩⟩

def observe (a : Snapshot) (xs : List Nat) :=
  (expect (a.record.length.getD 0 = xs.length)).bind fun _ => collect a 0 xs

theorem observed_iff : Trace (observe a xs) () () () ↔ Observed a xs := by
  rw [observe,followed,expect_iff,collected_iff]
  exact ⟨fun ⟨size,ran⟩ => ⟨size,ran⟩,fun ok => ⟨ok.size,ok.read⟩⟩

end JsProof.Test262.TypedViewComposition
