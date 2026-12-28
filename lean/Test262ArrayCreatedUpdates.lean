import Test262ArrayCreatedDescriptor

/-!
A saved element is evaluated before the update or deletion. The later
read is a distinct operation. A rejected mutation cannot discharge an
assertion about the resulting value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open Compound.ArithmeticNumber (sum product quotient remainder)
def change (h : Memory) (i k n : Nat) : Option Memory := do
  let temp ← Indexed.read h i (indexKey k)
  let .primitive (.number old) ← Indexed.read h i (indexKey k) | none
  let next ← sum old (.ofNat n)
  let t ← ArrayDelete.write h i k (.primitive (.number next))
  let current ← Indexed.read t i (indexKey k)
  guard (!Properties.same current temp)
  return t

def remove (h : Memory) (i k : Nat) : Option Memory := do
  let temp ← Indexed.read h i (indexKey k)
  let t ← ArrayDelete.erase h i k
  guard (!Properties.same temp .undef)
  guard (checkedField t i (indexKey k) .undef)
  return t

variable {h t : Memory} {i k n : Nat}

theorem changed (ok : change h i k n = some t) :
    ∃ old next, Get IteratorCells.invoke h i (indexKey k) (.object i) h.nodes.length
      (.normal (.primitive (.number old)),h) ∧ sum old (.ofNat n) = some next ∧
      ArrayDelete.Written h i k (.primitive (.number next)) t ∧
      Get IteratorCells.invoke t i (indexKey k) (.object i) t.nodes.length
        (.normal (.primitive (.number next)),t) ∧
      Properties.same (.primitive (.number next)) (.primitive (.number old)) = false := by
  obtain ⟨v,temp,rest⟩ := unpack ok
  obtain ⟨x,seen,rest⟩ := unpack rest
  cases Option.some.inj (temp.symm.trans seen)
  cases v with
  | primitive d =>
    cases d with
    | number old =>
      obtain ⟨next,op,rest⟩ := unpack rest
      obtain ⟨_,write,rest⟩ := unpack rest
      obtain ⟨after,read,rest⟩ := unpack rest
      obtain ⟨_,test,done⟩ := unpack rest
      cases done
      have stored := ArrayDelete.written write
      have same := Get.deterministic stored.visible (Indexed.get_data read IteratorCells.invoke)
      cases same
      exact ⟨_,_,Indexed.get_data temp _,op,stored,stored.visible,by simpa only [Bool.not_eq_true'] using guarded test⟩
    | _ => cases rest
  | _ => cases rest

theorem removed (ok : remove h i k = some t) :
    ∃ v, Get IteratorCells.invoke h i (indexKey k) (.object i) h.nodes.length
      (.normal v,h) ∧ Properties.same v .undef = false ∧
      Deletion.Removed h i (indexKey k) (.normal true,t) ∧
      Get IteratorCells.invoke t i (indexKey k) (.object i) t.nodes.length (.normal .undef,t) := by
  obtain ⟨v,hit,rest⟩ := unpack ok
  obtain ⟨_,del,rest⟩ := unpack rest
  obtain ⟨_,test,rest⟩ := unpack rest
  obtain ⟨_,found,done⟩ := unpack rest
  cases done
  exact ⟨v,Indexed.get_data hit _,by simpa only [Bool.not_eq_true'] using guarded test,
    (ArrayDelete.erased del).2,checked_get (guarded found)⟩
end JsProof.Test262.ArrayCreated
