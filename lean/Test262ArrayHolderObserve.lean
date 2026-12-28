import Test262ArrayHolderJoin

/-!
The postcondition inspects the holder after the result assertion,
including any reads by toString. An own-property test uses its exact
text argument and the existing ordinary hasOwnProperty algorithm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
def conversion : Conversion.Operations State where
  get h i k := Objects.get IteratorCells.invoke h i k (.object i) h.nodes.length
  callable _ _ := false
  call _ _ _ _ := none

def visible (i : ObjectId) (_ : Key) := decide (i = holder)

def inspect (h : Memory) : Check → Option Memory
  | .own k b => do
    guard (checkedField h holder (key "hasOwnProperty") (.object ownId))
    let (.normal (.primitive (.flag actual)),t) ←
      OwnCheck.Probe.run conversion Symbols.Constant.toPrimitive.id visible .hasOwnProperty
        (.object holder) (.primitive (.text k)) h | none
    guard (decide (actual = b))
    return t
  | .typeOf field s => do
    let x ← Indexed.read h holder (key field)
    guard (decide (IntrinsicType.typeOf (fun _ => false) x = .primitive (.text s)))
    return h

def check (n : Nat) (h : Memory) (v : V) : Goal → Option Memory
  | .truth => if GeneratorMeta.truth v then some h else none
  | .value d => if Properties.same v (.primitive d) then some h else none
  | .length n => do
    let .object i := v | none
    guard (checkedField h i lengthKey (num n))
    return h
  | .text s => do
    let .object i := v | none
    let (.normal (.primitive (.text actual)),t) ← stringify n h i | none
    guard (decide (actual = s))
    return t

def observe (p : Program) (tr : Trail State) : Option Memory := do
  let .normal v := tr.result | none
  guard (!tr.heap.extra.bad)
  let h ← check p.home.items.length tr.heap v p.goal
  inspect h p.check

variable {h t : Memory} {i : ObjectId} {n : Nat} {s k : Text} {b : Bool} {x : String}

theorem observed_own (ok : inspect h (.own k b) = some t) :
    Get IteratorCells.invoke h holder (key "hasOwnProperty") (.object holder)
      h.nodes.length (.normal (.object ownId),h) ∧
    OwnCheck.Probe.Checked conversion Symbols.Constant.toPrimitive.id visible .hasOwnProperty
      (.object holder) (.primitive (.text k)) h (.normal (flag b),t) := by
  obtain ⟨_,fn,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack rest
  refine ⟨checked_get (guarded fn),?_⟩
  cases status with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | flag actual =>
        obtain ⟨_,eq,next⟩ := unpack done
        cases next
        cases of_decide_eq_true (guarded eq)
        exact OwnCheck.Probe.run_iff.mp ran
      | _ => cases done
    | _ => cases done
  | _ => cases done

theorem observed_type (ok : inspect h (.typeOf x s) = some t) :
    h = t ∧ ∃ v, Get IteratorCells.invoke h holder (key x) (.object holder)
      h.nodes.length (.normal v,h) ∧
      IntrinsicType.typeOf (fun _ => false) v = .primitive (.text s) := by
  obtain ⟨v,found,rest⟩ := unpack ok
  obtain ⟨_,eq,done⟩ := unpack rest
  cases done
  exact ⟨rfl,v,Indexed.get_data found _,of_decide_eq_true (guarded eq)⟩

theorem observed_text (ok : check n h (.object i) (.text s) = some t) :
    stringify n h i = some (.normal (.primitive (.text s)),t) := by
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | text actual =>
        obtain ⟨_,eq,next⟩ := unpack done
        cases next
        cases of_decide_eq_true (guarded eq)
        exact ran
      | _ => cases done
    | _ => cases done
  | _ => cases done
end JsProof.Test262.ArrayHolder
