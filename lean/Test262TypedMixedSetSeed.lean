import Test262TypedMixedSetRead
import Test262TypedSetTablesReady

/-!
All factories produce views with the same element layout. Only their
current length mode varies. Compute deterministic bytes for a column
of exact non-NaN values and connect them to the factory proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)

def candidate (p : Input) :=
  Supply.factory.support .mutable p.sample &&
    decide (p.sample.length = 8 ∧ p.index+2 ≤ p.sample.length) &&
    TypedSetTables.permitted p.assigned

def word (e : Element) (x : Datum) : Nat :=
  (((format e).encode (converted e x)).getD (0,false)).1

def seed (e : Element) (le : Bool) : Nat → Column → Bytes → Bytes
  | _,[],h => h
  | i,x::xs,h =>
    let k := (region (record 0 e .passthrough) le i).write (word e x) h
    seed e le (i+1) xs k

def bytesOf (p : Input) (e : Element) (le : Bool) := seed e le 0 p.sample zeros

def target (p : Input) (e : Element) (f : Factory) := record p.sample.length e f

variable {e : Element} {le : Bool} {xs : Column} {p : Input} {f : Factory} {flags : Features}

theorem seeded (ok : xs.all (exactCell e) = true) (n : Nat) (f : Factory) (le : Bool)
    (i : Nat) (h : Bytes) : Filled (record n e f) le i xs h (seed e le i xs h) := by
  induction xs generalizing i h with
  | nil => exact .nil
  | cons x tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨bits,nan,encode,decode⟩ := ByteConversions.compare_iff.mp ok.1
    have computed : word e x = bits := by rw [word,encode];rfl
    rw [seed,computed]
    exact .cons encode decode ((region (record n e f) le i).stores bits h) (ih ok.2 _ _)

theorem prepared (ok : candidate p = true) (exactly : p.sample.all (exactCell e) = true)
    (visit : f ∈ Policy.mutable.visits flags) (le : Bool) :
    Initialized .factory p.sample e f le (bytesOf p e le) := by
  rw [candidate,Bool.and_eq_true,Bool.and_eq_true] at ok
  have ready := ok.1.1
  have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ready).1).1
  have bound := Nat.le_trans small (show 10 ≤ 4096 by decide)
  have size := TypedStaticStore.sized e bound
  have first := TypedSetTables.selected ready visit
  have built := TypedArraySetup.built size (TypedArrayIndex.chosen first)
  have put := seeded exactly p.sample.length f le 0 zeros
  refine ⟨small,⟨built,TypedStaticStore.length bound e _,put,?_,?_⟩,
    TypedStaticStore.length bound e _,?_⟩
  · intro impossible;cases impossible
  · intro impossible;cases impossible
  intro j v hit
  have read := put.read hit
  rw [Nat.zero_add] at read
  exact read
end JsProof.Test262.TypedMixedSet
