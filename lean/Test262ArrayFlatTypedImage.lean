import Test262ArrayFlatTypedSyntax
import Test262ForOfTypedImage

/-!
ECMA-262 (2025) §§23.2.5.1.4, 23.2.5.1.6 and 10.4.5.16–18.
A length argument observes zero-initialized storage. A dense literal
writes every element to that storage. The mirror works on both byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

open TypedArrays (Fixed)
open ForOf.Typed (cell supported Mirrors datum Initialization allocate_bytes initialized)
open DataViews (Bytes zeros)

def fixed (id buf : ObjectId) (xs : List Nat) : Fixed := ⟨id,buf,.int32,xs.length⟩

def Image (a : Fixed) (little : Bool) (k : Bytes) : Input → Prop
  | .list xs => Initialization a .int32 little 0 xs zeros k
  | .length _ => k = zeros

theorem zero_cell {n i x} (found : cell (List.replicate n 0) i = some x) : x = 0 := by
  induction n generalizing i with
  | zero => cases found
  | succ n ih =>
    rw [List.replicate_succ] at found
    cases i with
    | zero => cases found;rfl
    | succ i => exact ih found

theorem zero_mirror (id buf n : Nat) (little : Bool) :
    Mirrors (fixed id buf (List.replicate n 0)) .int32 little (List.replicate n 0) zeros := by
  refine ⟨rfl,rfl,?_⟩
  intro i x atIndex
  have bound : i < (fixed id buf (List.replicate n 0)).count := ForOf.Typed.cell_length atIndex
  have zero := zero_cell atIndex
  subst x
  rw [Fixed.get,ite_eq_left bound,DataViews.Span.read]
  rw [DataViews.pack_zero (bytes:=zeros) (fun _ => rfl)]
  rfl

def ready (p : Input) := p.cells.all (supported .int32)

def Physical (p : Input) (id buf : Nat) :=
  let a := fixed id buf p.cells
  a.record.length = some p.cells.length ∧ ∀ little,
    ∃ k, Image a little k p ∧ Mirrors a .int32 little p.cells k

theorem physical {p : Input} (ok : ready p = true) (id buf : Nat) :
    Physical p id buf := by
  refine ⟨Fixed.length _,?_⟩
  intro little
  cases p with
  | length n => exact ⟨zeros,rfl,zero_mirror id buf n little⟩
  | list xs =>
    have space : 0 + xs.length ≤ (fixed id buf xs).count := by
      rw [Nat.zero_add];exact Nat.le_refl _
    obtain ⟨k,init⟩ := allocate_bytes (a:=fixed id buf xs) (f:=.int32)
      rfl space ok little zeros
    exact ⟨k,init,initialized init rfl rfl⟩

theorem cells_literal (xs : List Nat) (i : Nat) :
    Arrays.slot ((xs.map num).map some) i = (cell xs i).map num := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem literal_image {xs : List Nat} {v h t}
    (built : ArrayFlat.build h (xs.map num) = some (v,t)) :
    ∃ i o, v = .object i ∧ h.node i = none ∧ t.node i = some o ∧
      Arrays.lengthOf o = some (xs.length,true) ∧
      ∀ j, j < Arrays.maxLength →
        o.own (indexKey j) = ((cell xs j).map num).map Descriptor.fresh := by
  obtain ⟨i,o,obj,fresh,present,_,_,len,all⟩ := ArrayFlat.built built
  rw [List.length_map] at len
  refine ⟨i,o,obj,fresh,present,len,?_⟩
  intro j small
  rw [all j small,cells_literal]
end JsProof.Test262.ArrayFlatTyped
