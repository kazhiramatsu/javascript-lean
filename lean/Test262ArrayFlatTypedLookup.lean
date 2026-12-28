import Test262ArrayFlatTypedRealm

/-!
ECMA-262 (2025) §§10.4.5.3, 10.4.5.5 and 23.2.3.21.
Intercept natural array-index keys only on the typed receiver. All
length and constructor reads go through ordinary getter dispatch.
The proof covers successful reads and out-of-bounds holes.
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

open ForOf.Typed (cell Mirrors datum)
open TypedArrays (Fixed)
open DataViews (Bytes)
open Objects.ArrayFlat (Executes invoke invoke_iff)

def readCell (xs : List Nat) (i : Nat) := ((cell xs i).map num).getD .undef

theorem read_matches {xs : List Nat} {id buf little k}
    (mirror : Mirrors (fixed id buf xs) .int32 little xs k) (i : Nat) :
    readCell xs i = (fixed id buf xs).get .int32 little i k := by
  unfold readCell
  cases hit : cell xs i with
  | none => exact ((fixed id buf xs).out_of_range (ForOf.Typed.no_cell hit) .int32 little k).symm
  | some x => exact (mirror.read i x hit).symm

structure Site where
  id : Nat
  xs : List Nat
  getter : Nat
  poison : Text

def Site.calls (a : Site) : Calls State := fun fn self args h =>
  if self = .object a.id ∧ args = [] then
    if fn = lengthFn then (.normal (num a.xs.length),h)
    else if fn = a.getter then (.throwValue (.primitive (.text a.poison)),h)
    else ArrayCopy.unknown h
  else IteratorCells.invoke fn self args h

def Site.base (a : Site) : ArraySearch.Ops State :=
  let defaultOps := ArraySearch.ordinary a.calls ArrayBorrow.box ArrayFlat.convert
  {defaultOps with
    has := fun h i k => do
      if i = a.id then
        let n ← k.arrayIndex
        return (.normal (decide (n < a.xs.length)),h)
      defaultOps.has h i k
    get := fun h i k => do
      if i = a.id then
        if let some n := k.arrayIndex then return (.normal (readCell a.xs n),h)
        guard (decide (k = lengthKey ∨ k = ArraySpecies.ctorKey))
      defaultOps.get h i k}

theorem hasIndex (s : Site) (h : Memory) {i} (ok : i < Arrays.maxLength) :
    s.base.has h s.id (indexKey i) = some (.normal (decide (i < s.xs.length)),h) := by
  unfold Site.base
  dsimp only
  rw [ite_eq_left rfl,Arrays.indexKey_parses ok]
  rfl

theorem getIndex (s : Site) (h : Memory) {i} (ok : i < Arrays.maxLength) :
    s.base.get h s.id (indexKey i) = some (.normal (readCell s.xs i),h) := by
  unfold Site.base
  dsimp only
  rw [ite_eq_left rfl,Arrays.indexKey_parses ok]
  rfl

def Access (s : Site) (buf : Nat) :=
  let a := fixed s.id buf s.xs
  ∀ little, ∃ k, Mirrors a .int32 little s.xs k ∧
    ∀ h i, i < Arrays.maxLength →
      s.base.has h s.id (indexKey i) = some (.normal (decide (i < a.count)),h) ∧
      s.base.get h s.id (indexKey i) = some (.normal (a.get .int32 little i k),h)

theorem access {p id buf} (ok : Physical p id buf) (f : Nat) (msg : Text) :
    Access ⟨id,p.cells,f,msg⟩ buf := by
  intro little
  obtain ⟨k,_,mirror⟩ := ok.2 little
  refine ⟨k,mirror,?_⟩
  intro h i small
  exact ⟨hasIndex _ _ small,(getIndex _ _ small).trans
    (congrArg (fun v => some (Completion.normal v,h)) (read_matches mirror i))⟩

theorem blocked (s : Site) (h : Memory) (different : s.getter ≠ lengthFn) :
    s.calls s.getter (.object s.id) [] h =
      (.throwValue (.primitive (.text s.poison)),h) := by
  unfold Site.calls
  rw [ite_eq_left (And.intro rfl rfl),ite_eq_right different,ite_eq_left rfl]

def Site.ops (s : Site) := engine s.base mapped

def Site.run (s : Site) (h : Memory) := invoke s.ops 32 1 h (request s.id)
end JsProof.Test262.ArrayFlatTyped
