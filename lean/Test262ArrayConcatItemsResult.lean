import Test262ArrayConcatItemsEdit
import ObjectArrayConcatStop

/-!
Preserve the evaluation order of the two operands of compareArray.
The expected array literal allocates either before or after concat. A
successful observation compares both lengths and every indexed Get.
An absent result slot compares equal to an explicit undefined item.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)

def same (h : Memory) (i j n : Nat) :=
  checkedField h i lengthKey (num n) &&
  checkedField h j lengthKey (num n) &&
  IteratorCells.everyIndex (IteratorCells.equalRead h i j) n

def Same (h : Memory) (i j n : Nat) :=
  Reads h i lengthKey (num n) ∧ Reads h j lengthKey (num n) ∧
  ∀ k, k < n → ∃ v, Reads h i (indexKey k) v ∧ Reads h j (indexKey k) v

theorem compared {h : Memory} {i j n} (ok : same h i j n = true) : Same h i j n := by
  obtain ⟨lengths,items⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp lengths
  exact ⟨checked_get a,checked_get b,fun k lt =>
    IteratorCells.matched (IteratorCells.everyIndex_ok items k lt) _⟩

def Check.literal (c : Check) := IteratorCells.literal (c.answer.map some)
def Check.before (c : Check) (h : Memory) :=
  if c.swapped then (h.allocate c.literal).2 else h
def Check.finish (c : Check) (h t : Memory) :=
  if c.swapped then (h.nodes.length,t) else t.allocate c.literal

def Check.run (h : Memory) (c : Check) : Option Memory := do
  let u := c.before h
  guard (checkedField u source methodKey (.object methodId))
  let (.normal v,t) ← ArrayConcat.invoke ops u (.object source) (arguments c.twice) 40 | none
  let .object i := v | none
  let (j,z) := c.finish h t
  guard (same z i j c.answer.length)
  return z

def Check.Holds (h : Memory) (c : Check) (z : Memory) :=
  let u := c.before h
  Reads u source methodKey (.object methodId) ∧
    ∃ i t n j, ArrayConcat.Executes ops u (.object source) (arguments c.twice) (.normal (.object i),t) n ∧
      c.finish h t = (j,z) ∧ Same z i j c.answer.length

theorem result {h c z} (ok : Check.run h c = some z) : Check.Holds h c z := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨status,t⟩,ran,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,valid,finish⟩ := unpack ok
      cases finish
      obtain ⟨n,steps,_⟩ := ArrayConcat.invoke_iff.mp ran
      exact ⟨checked_get (guarded method),i,t,n,_,steps,rfl,compared (guarded valid)⟩
    | _ => cases ok
  | _ => cases ok


def raising (h : Memory) : Option Memory := do
  guard (checkedField h source methodKey (.object methodId))
  let (.normal (i,target),r) ← ArrayConcat.beginCall ops h (.object source) | none
  let (.throwValue e,t) ← ArrayConcat.visit ops target 40 r 0 [.object i,.object control] | none
  guard (freshError t e ArrayCopy.testProto)
  return t

def Raised (h t : Memory) :=
  Reads h source methodKey (.object methodId) ∧
    ∃ e n, freshError t e ArrayCopy.testProto = true ∧
      ArrayConcat.Executes ops h (.object source) (arguments true) (.throwValue e,t) n ∧
      ∀ tail, ArrayConcat.Executes ops h (.object source) (.object control :: tail) (.throwValue e,t) n

theorem finish_safe {target h n e t} :
    ArrayConcat.finish ops target h n ≠ some (.throwValue e,t) := by
  intro eq
  obtain ⟨⟨status,u⟩,write,rest⟩ := Assign.map_some eq
  change IteratorMutate.put h target lengthKey (ArrayCallback.indexValue n) =
    some (status,u) at write
  obtain ⟨_,_,write⟩ := unpack write
  obtain ⟨_,_,write⟩ := unpack write
  obtain ⟨⟨_,w⟩,_,write⟩ := unpack write
  cases w with
  | false => cases write
  | true =>
    obtain ⟨_,_,write⟩ := unpack write
    cases write
    cases rest

theorem no_later_read {target r n e t xs}
    (ok : ArrayConcat.Visits ops target r 0 xs (.throwValue e,t) n) (tail : List V) :
    ArrayConcat.Visits ops target r 0 (xs ++ tail) (.throwValue e,t) n := by
  obtain ⟨before,start,cursor,_,stop⟩ := ok.first_abrupt trivial
  rcases stop with done | ⟨item,after,rfl,_,suffix⟩
  · exact False.elim (finish_safe done.2.1)
  · rw [List.append_assoc,List.cons_append]
    exact suffix _

theorem raised {h t} (ok : raising h = some t) : Raised h t := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨start,r⟩,began,ok⟩ := unpack ok
  cases start with
  | normal pair =>
    obtain ⟨i,target⟩ := pair
    obtain ⟨⟨status,u⟩,ran,ok⟩ := unpack ok
    cases status with
    | throwValue e =>
      obtain ⟨_,proper,finish⟩ := unpack ok
      cases finish
      obtain ⟨n,steps,_⟩ := (ArrayConcat.visit_iff (Nat.zero_le 40)).mp ran
      exact ⟨checked_get (guarded method),e,n,guarded proper,
        .run began (no_later_read steps [.object control]),fun tail =>
          .run began (no_later_read steps tail)⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayConcatItems
