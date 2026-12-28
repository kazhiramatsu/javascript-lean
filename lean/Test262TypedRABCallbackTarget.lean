import Test262TypedRABCallbackRun
import Test262TypedSpeciesDefaultCreate

/-!
Use the ordinary constructor and symbol lookup for both the base constructors
and the three subclasses. The species getter returns its receiver. Map allocates
before traversal and filter allocates on the final source, even if now invalid.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)
open IteratorResizeCallback (Physical physical concrete phase handle callbackId)
open TypedArrays.Callback (Plan Traversal)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayIndex (Filled exactCell)
open TypedArrays.Species (Produced)
open ForOf.Resize (scalar conversion)

-- Separate the ordinary lookup heap from integer-indexed storage. Object
-- zero in this projection names the source. The witness keeps the same
-- backing store and shape even if its capacity changed during iteration.
def source (w : Witness) := {w with id:=0}

theorem same_shape (w : Witness) :
    (source w).length = w.length ∧ (source w).view = w.view ∧
    (source w).capacity = w.capacity := ⟨rfl,rfl,rfl⟩

def home (derived : Bool) :=
  if derived then
    (TypedSpecies.initial.setNode 2 {prototype:=some 16}).setNode 16 {prototype:=some 14}
  else TypedSpecies.initial

def selected (derived : Bool) :=
  (TypedSpecies.call 15 (.object 2) [] (home derived)).2

theorem choose (derived : Bool) :
    SpeciesConstructor.Selected TypedSpecies.selection (home derived) 0
      (.normal 2,selected derived) ∧
    (selected derived).extra.calls = [⟨15,.object 2,[]⟩] := by
  cases derived <;> exact ⟨SpeciesConstructor.run_iff.mp rfl,rfl⟩

def Creates (w : Witness) (n : Nat) (derived : Bool) : Prop :=
  let dst := fresh w.view.element n
  Produced (TypedSpeciesDefault.returned 2 (.size n) dst id)
    (source w) (.size n) (home derived) (.normal dst,selected derived) ∧
  dst.length = some n ∧ dst.id ≠ (source w).id

theorem creates (w : Witness) (n : Nat) (derived : Bool) : Creates w n derived :=
  ⟨TypedSpeciesDefault.produced (src:=source w) (choose derived).1
    ⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,rfl⟩ id,
   fresh_length _ _,show TypedSpecies.resultId ≠ 0 by decide⟩

def value (big : Bool) (i : Nat) : Datum :=
  if big then .big (.ofNat i) else .number (.ofNat i)

def small (big : Bool) (x : Datum) :=
  decide (x = value big 0 ∨ x = value big 2 ∨ x = value big 4 ∨ x = value big 6)

theorem codec (e : Element) {i : Nat} (lt : i < 11) :
    exactCell e (value (format e).big i) = true := by
  have hit := ByteConversions.compare_iff.mpr (IteratorResize.small e lt)
  have same : conversion e i = TypedArrayIndex.converted e (scalar e i) := by
    cases e <;> rfl
  rw [same] at hit
  exact hit

theorem exact_output (e : Element) {xs : List Datum}
    (ok : xs.all (small (format e).big) = true) : xs.all (exactCell e) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih tail⟩
    rcases of_decide_eq_true head with h|h|h|h <;> rw [h] <;> exact codec _ (by decide)

def Stored (e : Element) (le : Bool) (n : Nat) (xs : List Datum) : Prop :=
  xs.length = n ∧ ∃ last, Filled (fresh e n) le 0 xs zeros last ∧
    ∀ i x, ByteConversions.atIndex xs i = some x →
      (TypedArrayIndex.Snapshot.mk (fresh e n) le last).value i = .primitive x

theorem stored {e : Element} {n : Nat} {xs : List Datum} (le : Bool)
    (ok : xs.all (small (format e).big) = true) (len : xs.length = n) :
    Stored e le n xs := by
  obtain ⟨last,wrote⟩ := TypedArrayIndex.fill (w:=fresh e n) (exact_output e ok) le 0 zeros
  refine ⟨len,last,wrote,?_⟩
  intro i x cell
  have hit := wrote.read cell
  rw [Nat.zero_add] at hit
  exact hit

def validated (w : Witness) :=
  TypedArrays.validate (TypedSpeciesDefault.expose w) (fun _ => w.capacity) (.object w.id)

theorem validates {c : Case} {e : Element} {le : Bool} {before after : Block}
    (both : Physical c e le before after) (ok : c.view.region.endPos ≤ 4) :
    let w := c.view.region.record e before
    w.length = some c.length ∧ validated w = .normal w := by
  have measured : (c.view.region.record e before).length = some c.length := by
    rw [IteratorResize.measured both.original,IteratorResizeCallback.Case.length,
      IteratorResizeCallback.cells,Region.length,
      ite_eq_left (show c.view.region.endPos ≤ (written 4).size from ok)]
    rfl
  exact ⟨measured,TypedSpeciesDefault.valid_result measured⟩
end JsProof.Test262.TypedRABCallback
