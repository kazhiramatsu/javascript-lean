import Test262ArrayFlatTypedRecords

/-!
Both comparisons use object identity, including the indexed getter's
self-reference. A second receiver is built only after the first result
and its distinct identity have been observed.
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

open Objects.ArrayFlat (Executes invoke invoke_iff)

def Nested.finish (p : Nested) (h : Memory) (f : Frame) (i j : Nat) : Option Memory := do
  let (v,t) ← ArrayFlat.build h (p.want.map (f.resolve i))
  guard (ArrayFlat.compare t (.object j) v)
  guard (decide (j ≠ i))
  let o ← t.node j
  guard (decide (o.prototype = some arrayProto))
  guard (checkedField t arrayCtor (key "prototype") (.object arrayProto))
  return t

def Nested.Finished (p : Nested) (h : Memory) (f : Frame) (i j : Nat) (t : Memory) :=
  ∃ v o, ArrayFlat.build h (p.want.map (f.resolve i)) = some (v,t) ∧
    ArrayFlat.EqualElements t (.object j) v ∧ j ≠ i ∧ t.node j = some o ∧
    o.prototype = some arrayProto ∧ Reads t arrayCtor (key "prototype") (.object arrayProto)

theorem finished {p : Nested} {h f i j t} (ok : p.finish h f i j = some t) :
    p.Finished h f i j t := by
  obtain ⟨⟨v,_⟩,built,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨_,different,ok⟩ := unpack ok
  obtain ⟨o,item,ok⟩ := unpack ok
  obtain ⟨_,link,ok⟩ := unpack ok
  obtain ⟨_,read,ok⟩ := unpack ok
  cases ok
  exact ⟨v,o,built,ArrayFlat.compared (guarded same),of_decide_eq_true (guarded different),
    item,of_decide_eq_true (guarded link),checked_get (guarded read)⟩

def Nested.run (p : Nested) : Option Memory := do
  let (f,h) ← p.setup
  let z ← p.original f h
  let (i,g,u) := f.wrap p.count z
  guard (decide (g ≠ ArrayFlatLike.poison))
  let t ← enter u
  let (.normal (.object j),k) ← invoke (p.ops f i g) 32 1 t (request i) | none
  guard (decide (k.extra.bad = false))
  p.finish k f i j

def Nested.Done (p : Nested) (result : Memory) :=
  ∃ f h z i g u t j k, p.Setup f h ∧ p.Original f h z ∧ f.wrap p.count z = (i,g,u) ∧
    (∀ h, p.calls f i g g (.object i) [] h = (.normal (.object i),h)) ∧
    (∀ h, p.calls f i g ArrayFlatLike.poison (.object f.last) [] h =
      (.throwValue (.primitive (.text p.poison)),h)) ∧
    Entered u t ∧ Executes (p.ops f i g) 32 1 t (request i) (.normal (.object j),k) ∧
    k.extra.bad = false ∧ p.Finished k f i j result

theorem wrapped {p : Nested} {result} (ok : p.run = some result) :
    p.Done result := by
  obtain ⟨⟨f,h⟩,start,ok⟩ := unpack ok
  obtain ⟨z,first,ok⟩ := unpack ok
  obtain ⟨_,distinct,ok⟩ := unpack ok
  obtain ⟨t,enter,ok⟩ := unpack ok
  obtain ⟨⟨status,k⟩,ran,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,good,ok⟩ := unpack ok
      exact ⟨f,h,z,_,_,_,t,j,k,setup_ok start,original_ok first,rfl,
        self_get _ _ _ _,denied _ _ (of_decide_eq_true (guarded distinct)),
        entered enter,invoke_iff.mp ran,of_decide_eq_true (guarded good),finished ok⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayFlatTyped
