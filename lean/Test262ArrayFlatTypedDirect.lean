import Test262ArrayFlatTypedLookup

/-!
A throwing own constructor is installed before the inherited call.
Certify the species branch independently of successful execution and
use strict prototype reachability for the result's instanceof test.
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

open Objects.ArrayFlat (Executes invoke_iff)

def disjoint (h : Memory) (i : Nat) :=
  (h.node i).isSome && !(h.extra.destinations.contains i || i == arrayProto)

theorem skipped {h i} (no : disjoint h i = true) :
    ∀ n, ArraySpecies.create ArrayFlat.species h i n = ArrayFlat.species.fresh h n := by
  rw [disjoint,Bool.and_eq_true,Bool.not_eq_true'] at no
  apply ArraySpecies.non_array
  change ArrayFlat.isArray h i = some (.normal false,h)
  unfold ArrayFlat.isArray
  cases node : h.node i with
  | none => rw [node] at no;cases no.1
  | some item => rw [no.2];rfl

def Attempt.site (a : Attempt) (i f : Nat) : Site := ⟨i,a.input.cells,f,a.poison⟩

def Attempt.run (h : Memory) (a : Attempt) : Option Memory := do
  let (i,u) ← allocate h a.input
  let (f,t) ← poisonCtor u i
  guard (decide (f ≠ lengthFn))
  let g ← enter t
  guard (disjoint g i)
  let (.normal (.object j),w) ← (a.site i f).run g | none
  guard (decide (w.extra.bad = false))
  let z ← observe w j a.want
  guard (checkedField z ctorId dataProto (.object typedProto))
  let b ← Lineage.contains z j typedProto
  guard (decide (b = a.typed))
  return z

def Attempt.Done (h : Memory) (a : Attempt) (z : Memory) :=
  ∃ i u f t g j w, Allocated h a.input i u ∧ Poisoned u i f t ∧
    (∀ buf, Physical a.input i buf → Access (a.site i f) buf) ∧
    (a.site i f).calls f (.object i) [] g = (.throwValue (.primitive (.text a.poison)),g) ∧
    Entered t g ∧ (∀ n, ArraySpecies.create ArrayFlat.species g i n =
      ArrayFlat.species.fresh g n) ∧
    Executes (a.site i f).ops 32 1 g (request i) (.normal (.object j),w) ∧
    w.extra.bad = false ∧ Observed w j a.want z ∧
    Reads z ctorId dataProto (.object typedProto) ∧ (a.typed = true ↔ Reach z j typedProto)

theorem completed {h a z} (ok : Attempt.run h a = some z) : Attempt.Done h a z := by
  obtain ⟨⟨i,u⟩,view,ok⟩ := unpack ok
  obtain ⟨⟨f,t⟩,trap,ok⟩ := unpack ok
  obtain ⟨_,fresh,ok⟩ := unpack ok
  obtain ⟨g,enter,ok⟩ := unpack ok
  obtain ⟨_,disjoint,ok⟩ := unpack ok
  obtain ⟨⟨status,w⟩,exec,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,good,ok⟩ := unpack ok
      obtain ⟨_,seen,ok⟩ := unpack ok
      obtain ⟨_,ctor,ok⟩ := unpack ok
      obtain ⟨b,walk,ok⟩ := unpack ok
      obtain ⟨_,result,ok⟩ := unpack ok
      cases ok
      have eq := of_decide_eq_true (guarded result)
      subst b
      exact ⟨i,u,f,t,g,j,w,allocated view,poisoned trap,(fun _ image => access image _ _),
        blocked (a.site i f) g (of_decide_eq_true (guarded fresh)),entered enter,
        skipped (guarded disjoint),invoke_iff.mp exec,of_decide_eq_true (guarded good),
        observed seen,checked_get (guarded ctor),Lineage.contains_iff walk⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayFlatTyped
