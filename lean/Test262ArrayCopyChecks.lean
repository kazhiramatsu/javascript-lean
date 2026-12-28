import Test262ArrayCopySpecies

/-!
Every comparison checks both lengths and all corresponding slots.
Nullish receivers must fail without a length read. A user exception is
distinguished by its prototype from built-in RangeError and TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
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

def Width.value : Width → V
  | .constant d => .primitive d
  | .hook _ => .object repeated

def Width.kind : Width → ConversionKind
  | .constant _ => .plain
  | .hook d => .returning d

def record (o : Object) (entries : List (Nat × Datum)) : Object :=
  entries.foldl (fun acc p => acc.put (indexKey p.1) (.fresh (.primitive p.2))) o

def Sized.realm (c : Sized) : Memory :=
  let base := plain.put lengthKey (.fresh c.width.value)
  initial c.call.method (record base c.entries) plain plain

def compare (h : Memory) (i : ObjectId) (xs : Elements) :=
  IteratorCells.atLength h i xs.length xs

def Sized.run (c : Sized) :=
  resolved c.call.method c.realm &&
  (normal (range c.width.kind inactive) c.realm c.call (.object source)).any
    (fun out => compare out.2 out.1 c.want)

def Sized.Passed (c : Sized) :=
  resolved c.call.method c.realm = true ∧ ∃ i t,
    Produced (range c.width.kind inactive) c.realm c.call (.object source) i t ∧
    compare t i c.want = true

def nullish (p : Datum × Call) :=
  let h := initial p.2.method plain plain plain
  resolved p.2.method h &&
    match invoke (range .plain inactive) h p.2.method (.primitive p.1) p.2.values with
    | some (.typeError,t) => !t.extra.bad
    | _ => false

def TypeError (p : Datum × Call) :=
  let h := initial p.2.method plain plain plain
  resolved p.2.method h = true ∧ ∃ t,
    Invoked (range .plain inactive) h p.2.method (.primitive p.1) p.2.values (.typeError,t)
      ∧ t.extra.bad = false

def abrupt (xs : Elements) (d : Datum) :=
  let h := initial .replaced (literal xs) plain plain
  method .replaced h source &&
    match invoke (range .raises inactive) h .replaced (.object source)
        [.object repeated,.primitive d] with
    | some (.throwValue e,t) => !t.extra.bad && freshError t e userProto
    | _ => false

def Abrupt (xs : Elements) (d : Datum) :=
  let h := initial .replaced (literal xs) plain plain
  method .replaced h source = true ∧ ∃ e t,
    Invoked (range .raises inactive) h .replaced (.object source)
        [.object repeated,.primitive d] (.throwValue e,t) ∧
      t.extra.bad = false ∧ freshError t e userProto = true

variable {c : Sized} {xs : Elements} {d : Datum} {p : Datum × Call} {i : ObjectId} {h : Memory}

theorem compared (ok : compare h i xs = true) :
    IteratorCells.sameLength h i (.number (.ofNat xs.length)) = true ∧
    ∃ n, Indexed.size (h.allocate (literal xs)).2 i = some n ∧ n ≤ 16 ∧
      ∀ k, k < n → IteratorCells.equalRead (h.allocate (literal xs)).2 i h.nodes.length k = true := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨size,IteratorCells.comparisons (Bool.and_eq_true_iff.mp all).2⟩

theorem sized (ok : c.run = true) : c.Passed := by
  obtain ⟨found,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨found,?_⟩
  cases hit : normal (range c.width.kind inactive) c.realm c.call (.object source) with
  | none => rw [hit] at ran;cases ran
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [hit] at ran
    exact ⟨_,_,normal_iff.mp hit,ran⟩

theorem nils (ok : nullish p = true) : TypeError p := by
  unfold nullish at ok
  dsimp only at ok
  obtain ⟨ready,check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨ready,?_⟩
  cases hit : invoke (range .plain inactive) (initial p.2.method plain plain plain)
      p.2.method (.primitive p.1) p.2.values with
  | none => rw [hit] at check; cases check
  | some pair =>
    obtain ⟨status,t⟩ := pair
    rw [hit] at check
    cases status with
    | typeError => exact ⟨_,invoke_iff.mp hit, by simpa only [Bool.not_eq_true'] using check⟩
    | _ => cases check

theorem user (ok : abrupt xs d = true) : Abrupt xs d := by
  unfold abrupt at ok
  dsimp only at ok
  obtain ⟨ready,check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨ready,?_⟩
  cases hit : invoke (range .raises inactive) (initial .replaced (literal xs) plain plain)
      .replaced (.object source) [.object repeated,.primitive d] with
  | none => rw [hit] at check; cases check
  | some pair =>
    obtain ⟨status,t⟩ := pair
    rw [hit] at check
    cases status with
    | throwValue =>
      obtain ⟨ok,id⟩ := Bool.and_eq_true_iff.mp check
      exact ⟨_,_,invoke_iff.mp hit,by simpa only [Bool.not_eq_true'] using ok,id⟩
    | _ => cases check
end JsProof.Test262.ArrayCopy
