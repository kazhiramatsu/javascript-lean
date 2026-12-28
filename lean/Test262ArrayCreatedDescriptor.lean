import Test262ArrayCreatedCall
import Test262ArrayDeleteResult

/-!
The descriptor is an allocated ordinary result, distinct from the
array. All four assertions access that object. The precondition on
array length is checked independently of descriptor materialization.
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
open IntrinsicOwn (Part)

def Flags.check (f : Flags) (h : Memory) (id : Nat) :=
  checkedField h id Part.value.key (.primitive f.value) &&
  checkedField h id Part.writable.key (flag f.writable) &&
  checkedField h id Part.enumerable.key (flag f.enumerable) &&
  checkedField h id Part.configurable.key (flag f.configurable)

def descriptor (h : Memory) (i n k : Nat) (f : Flags) : Option Memory := do
  let .primitive (.number len) ← Indexed.read h i lengthKey | none
  guard (len.gt (.ofNat n))
  let (.normal (.object j),t) ← IntrinsicOwn.getOwnDescriptor h i root (indexKey k) | none
  guard (f.check t j)
  return t

variable {h t : Memory} {i k n : Nat} {f : Flags}

theorem fields_read (ok : f.check h i = true) :
    Get IteratorCells.invoke h i Part.value.key (.object i)
      h.nodes.length (.normal (.primitive f.value),h) ∧
    Get IteratorCells.invoke h i Part.writable.key (.object i)
      h.nodes.length (.normal (flag f.writable),h) ∧
    Get IteratorCells.invoke h i Part.enumerable.key (.object i)
      h.nodes.length (.normal (flag f.enumerable),h) ∧
    Get IteratorCells.invoke h i Part.configurable.key (.object i)
      h.nodes.length (.normal (flag f.configurable),h) := by
  simp only [Flags.check,Bool.and_eq_true] at ok
  exact ⟨checked_get ok.1.1.1,checked_get ok.1.1.2,checked_get ok.1.2,checked_get ok.2⟩

theorem described (ok : descriptor h i n k f = some t) :
    ∃ len o d j, Get IteratorCells.invoke h i lengthKey (.object i)
      h.nodes.length (.normal (.primitive (.number len)),h) ∧ len.gt (.ofNat n) = true ∧
      h.node i = some o ∧ o.own (indexKey k) = some d ∧ j ≠ i ∧
      IntrinsicOwn.Fresh h t root j d ∧ f.check t j = true := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | primitive x =>
    cases x with
    | number len =>
      obtain ⟨_,gt,rest⟩ := unpack rest
      obtain ⟨⟨status,_⟩,fetch,done⟩ := unpack rest
      obtain ⟨o,node,eq⟩ := unpack fetch
      cases has : o.own (indexKey k) with
      | none =>
        rw [has] at eq
        cases eq
        cases done
      | some d =>
        rw [has] at eq
        cases eq
        obtain ⟨_,check,last⟩ := unpack done
        cases last
        have fresh := IntrinsicOwn.created h root d
        exact ⟨len,o,d,_,Indexed.get_data read _,guarded gt,node,has,fresh.distinct node,
          fresh,guarded check⟩
    | _ => cases rest
  | _ => cases rest

theorem slot_value {xs} (ok : ArrayDelete.Goal.check h (.object i) (.slots n xs) = true) :
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num n),h) ∧
    ∀ x ∈ xs, Get IteratorCells.invoke h i (indexKey x.1) (.object i)
      h.nodes.length (.normal (.primitive x.2),h) := ArrayDelete.slot_claims ok
end JsProof.Test262.ArrayCreated
