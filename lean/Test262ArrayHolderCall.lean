import Test262ArrayHolderRealm

/-!
The parameter obj always shadows a same-named global. The callback
receives the captured array as its final argument. Erasing a property
on the parameter leaves the global holder alone and vice versa.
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
def Handler.receiver (cb : Handler) (arg : ObjectId) :=
  if cb.target = "obj" then arg else holder

def answer (a : Response) (h : Memory) (args : List V) : Option Reply := do
  match a with
  | .add => ArrayDelete.answer h args .add
  | .predicate op n yes no => ArrayDelete.answer h args (.choose op n yes no)
  | .index n yes no =>
    let [x,.primitive (.number i),_] := args | none
    let y ← sum i (.ofNat n)
    let k := if GeneratorMeta.strict x (.primitive (.number y)) then yes else no
    return (.normal (.primitive k),h)

def invoke (cb : Handler) (i : ObjectId) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let z ← IteratorMutate.remove h (cb.receiver i) (key cb.property)
  answer cb.response z.2 fn.args

def ops (p : Program) (i : ObjectId) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with
    invoke := invoke p.body i
    allocate := ArraySpecies.create IteratorMutate.species}

def request (p : Program) (i : ObjectId) : ArrayCallback.Request :=
  ⟨p.method,.object i,.object mapFn,none⟩

def Deleted (cb : Handler) (i : ObjectId) (fn : Invocation) :=
  fn.callback = .object mapFn ∧ ArrayCallback.LastArgument fn i ∧
  ∃ (h t : Memory) (r : Reply),
    Deletion.Removed h (cb.receiver i) (key cb.property) (.normal true,t) ∧
      answer cb.response t fn.args = some r ∧ invoke cb i h fn = some r

variable {p : Program} {h : Memory} {tr : Trail State} {i : ObjectId}
  {fn : Invocation} {cb : Handler}

theorem event_body {ev} (run : ArrayCallback.Executes (ops p i) h (request p i) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) : Deleted p.body i fn := by
  have arg := ArrayCallback.original_receiver rfl run mem called
  cases run with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    change invoke p.body i prior fn = some result at ran
    obtain ⟨_,found,rest⟩ := unpack ran
    obtain ⟨⟨status,t⟩,removed,last⟩ := unpack rest
    refine ⟨of_decide_eq_true (guarded found),arg,prior,t,result,?_,last,ran⟩
    obtain ⟨⟨s,_⟩,_,done⟩ := unpack removed
    cases s with
    | normal b =>
      cases b <;> cases done
      exact IteratorMutate.erased removed
    | _ => cases done

theorem shadow (ok : Deleted cb source fn) (bound : cb.target = "obj") :
    ∃ (h t : Memory) (r : Reply),
      Deletion.Removed h source (key cb.property) (.normal true,t) ∧
      t.node holder = h.node holder ∧ invoke cb source h fn = some r := by
  obtain ⟨_,_,h,t,r,del,_,ran⟩ := ok
  rw [Handler.receiver,ite_eq_left bound] at del
  exact ⟨h,t,r,del,(del.frame (by decide : holder ≠ source)).1,ran⟩

theorem captured (ok : Deleted cb source fn) (outer : cb.target ≠ "obj") :
    ∃ (h t : Memory) (r : Reply),
      Deletion.Removed h holder (key cb.property) (.normal true,t) ∧
      t.node source = h.node source ∧ invoke cb source h fn = some r := by
  obtain ⟨_,_,h,t,r,del,_,ran⟩ := ok
  rw [Handler.receiver,ite_eq_right outer] at del
  exact ⟨h,t,r,del,(del.frame (by decide : source ≠ holder)).1,ran⟩
end JsProof.Test262.ArrayHolder
