import Test262ArrayAlphabetExecute

/-!
The result flag only ever changes from true to false. Every visited
pair must therefore satisfy the conditional check. The right isNaN is
computed only if the first is true. All indexed reads use data properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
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

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

open Objects.Strings (Coerced)
open IteratorCells (everyIndex everyIndex_ok)

def strict (a b : V) := ArraySearch.equal .indexOf a b

def Program.matches (p : Program) (a b : V) : Option Bool := do
  if p.guardNaN then
    if ← p.nan a then
      if ← p.nan b then return true
  return strict a b

def NumberTest (p : Program) (h : Memory) (x : V) (b : Bool) :=
  ∃ n, Coerced p.ops h x .number p.ops.codec.asNumber (.normal n,h) ∧ n.isNaN = b

inductive Pair (p : Program) (h : Memory) (a b : V) : Prop where
  | simple : p.guardNaN = false → strict a b = true → Pair p h a b
  | first : p.guardNaN = true → NumberTest p h a false → strict a b = true → Pair p h a b
  | second : p.guardNaN = true → NumberTest p h a true → NumberTest p h b false →
      strict a b = true → Pair p h a b
  | both : p.guardNaN = true → NumberTest p h a true → NumberTest p h b true → Pair p h a b

theorem matched {p : Program} {h a b} (ready : methods h = true)
    (ok : p.matches a b = some true) : Pair p h a b := by
  rw [Program.matches] at ok
  cases test : p.guardNaN <;> rw [test] at ok
  · exact .simple test (Option.some.inj ok)
  · obtain ⟨first,left,ok⟩ := unpack ok
    cases first with
    | false => exact .first test (nan_ok ready left) (Option.some.inj ok)
    | true =>
      obtain ⟨second,right,ok⟩ := unpack ok
      cases second with
      | false => exact .second test (nan_ok ready left) (nan_ok ready right) (Option.some.inj ok)
      | true => exact .both test (nan_ok ready left) (nan_ok ready right)

def Program.slot (p : Program) (h : Memory) (i : Nat) : Option Bool := do
  let x ← Indexed.read h leftId (indexKey i)
  let y ← Indexed.read h rightId (indexKey i)
  p.matches x y

def Program.checked (p : Program) (h : Memory) :=
  methods h && everyIndex (fun i => decide (p.slot h i = some true)) p.count

def Program.Compared (p : Program) (h : Memory) :=
  ∀ i, i < p.count → ∃ x y, Reads h leftId (indexKey i) x ∧
    Reads h rightId (indexKey i) y ∧ Pair p h x y

theorem compared {p : Program} {h} (ok : p.checked h = true) : p.Compared h := by
  rw [Program.checked,Bool.and_eq_true] at ok
  intro i lt
  have hit := of_decide_eq_true (everyIndex_ok ok.2 i lt)
  obtain ⟨x,left,hit⟩ := unpack hit
  obtain ⟨y,right,hit⟩ := unpack hit
  exact ⟨x,y,Indexed.get_data left _,Indexed.get_data right _,matched ok.1 hit⟩
end JsProof.Test262.ArrayAlphabet
