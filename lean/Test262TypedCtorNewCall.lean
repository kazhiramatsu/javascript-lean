import Test262TypedCtorNewObserve
import ObjectTypedEntry

/-!
A direct constructor call evaluates its argument expressions,
including any helper call and nested construction, before entering
the constructor with no NewTarget. No element conversion, prototype
lookup or allocation can occur during that outer call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Entry (First Path Enter proceed)
open DataViews (Error)
open TypedArraySetup (plan perform maximum)

def Actual.via : Actual → Bool
  | .omitted | .buffer .. => false
  | _ => true

def Actual.first (f : Factory) : Actual → First
  | .omitted => .omitted
  | .buffer .. => .object bufferId
  | .count n => if f = .passthrough then .number (.ofNat n) else .object bufferId
  | .infinity => .number .posInfinity
  | .record | .madeEmpty => .object bufferId
  | .typed .. => .object targetId

def Actual.valid (e : Element) : Actual → Bool
  | .buffer b => decide (b.size.eval e ≤ 4096)
  | .count n => decide (n ≤ 128)
  | .typed n => (Source.count n).valid e
  | _ => true

def FactoryReady (n : Nat) (e : Element) (f : Factory) :=
  f ≠ .immutable ∧
  perform (plan (n*e.bytes) f) ⟨0,0⟩ = some ⟨n*e.bytes,maximum (n*e.bytes) f⟩ ∧
  DataViews.toIndex (Number.ofNat n) = .ok n

def Actual.Prepared (e : Element) (f : Factory) (le : Bool) : Actual → Prop
  | .buffer b => DataViews.toIndex (Number.ofNat (b.size.eval e)) = .ok (b.size.eval e)
  | .count n => FactoryReady n e f
  | .madeEmpty => Arrays.literal (some 0) [] = some (Arrays.build (some 0) 0 []) ∧ FactoryReady 0 e f
  | .typed n => ∃ mem, Made (.count n) e f le mem
  | .omitted | .record | .infinity => True

theorem factory_ready {n : Nat} (small : n ≤ 128) (e : Element) {flags : Features} {f : Factory}
    (off : flags.immutable = false) (selected : f ∈ options true flags) : FactoryReady n e f := by
  have mem : f ∈ ((Source.count n).sample e).options flags := by
    rw [options_match (.count n) e flags (fun _ => off)]
    exact selected
  have factory := TypedArrayIndex.chosen mem
  have mutable := (TypedArraySetup.selected_mutable factory).1
  exact ⟨mutable,TypedArraySetup.sized _ _ mutable,
    DataViews.index_natural (Nat.le_trans small (by decide))⟩

theorem Actual.prepared {a : Actual} {e : Element} {flags : Features} {f : Factory}
    (ok : a.valid e = true) (off : a.via = true → flags.immutable = false)
    (selected : f ∈ options a.via flags) (le : Bool) : a.Prepared e f le := by
  cases a with
  | buffer b => exact DataViews.index_natural (Nat.le_trans (of_decide_eq_true ok) (by decide))
  | count n => exact factory_ready (of_decide_eq_true ok) e (off rfl) selected
  | typed n => exact made (x := .count n) ok off selected le
  | madeEmpty => exact ⟨rfl,factory_ready (Nat.zero_le _) e (off rfl) selected⟩
  | _ => trivial

structure Rejected (e : Element) (f : Factory) (le : Bool) (a : Actual) : Prop where
  entered : (TypedArrayBrands.Node.concrete e).callable = true
  prepared : a.Prepared e f le
  failure : Enter none (a.first f) (.error .typeError)
  preserved : ∀ {S A : Type} (h : Heap S) (next : Path → Heap S → Except Error A × Heap S),
    proceed none (a.first f) h next = (.error .typeError,h)

theorem rejected {e : Element} {f : Factory} {le : Bool} {a : Actual}
    (ready : a.Prepared e f le) : Rejected e f le a :=
  ⟨rfl,ready,.absent,TypedArrays.Entry.called _⟩
end JsProof.Test262.TypedCtorNew
