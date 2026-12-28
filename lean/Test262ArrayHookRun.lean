import Test262ArrayHookStart

/-!
Execute getter, deletion or setter, and failing resize in order. Require
the TypeError to occur at the final length write on the changed heap.
The result reconstructs a derivation of the shared ArrayUpdate machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

def Acquire.finalSize : Acquire → Nat
  | .getter => 0
  | .setter => 1

def Program.first (p : Program) (h : Memory) : Acquire → Option Memory
  | .getter => do
    let (.normal _,t) ← p.ops.base.get h source (indexKey 0) | none
    let (.normal (),u) ← p.ops.erase t source (indexKey 0) | none
    return u
  | .setter => do
    let [v] := p.values | none
    let (.normal (),t) ← p.ops.put h source (indexKey 0) v | none
    return t

def Program.run (p : Program) (h : Memory) : Option Memory := do
  guard (p.supported && checkedField h source (key (name p.method)) (.object (slot p.method)))
  guard (inherited h p.hook && checkedField h source lengthKey (num (startLength p.singleton)))
  let t ← p.first h p.hook
  let (.typeError,u) ← p.ops.put t source lengthKey (ArrayCallback.indexValue p.hook.finalSize) | none
  return u

def Triggered (p : Program) (h t : Memory) :=
  match p.hook with
  | .getter => ∃ g,
      Get p.calls h source (indexKey 0) (.object source) h.nodes.length (.normal .undef,g) ∧
      Body p h g ∧ Deletion.Removed g source (indexKey 0) (.normal true,t)
  | .setter => ∃ v, [v] = p.values ∧
      Set p.calls h source (indexKey 0) v (.object source) h.nodes.length (.normal true,t) ∧
      Body p h t

def Execution (p : Program) (h t : Memory) :=
  ArrayUpdate.Executes p.ops h ⟨.ends p.method,.object source,p.values⟩ (.typeError,t) 2

def Failed (p : Program) (h t : Memory) :=
  Get IteratorCells.invoke h source (key (name p.method)) (.object source) h.nodes.length
    (.normal (.object (slot p.method)),h) ∧
  Triggered p h t ∧
  Set p.calls t source lengthKey (ArrayCallback.indexValue p.hook.finalSize) (.object source)
    t.nodes.length (.normal false,t) ∧
  Execution p h t

variable {p : Program} {h t : Memory}

theorem triggered (shape : p.supported = true) (lookup : inherited h p.hook = true)
    (size : checkedField h source lengthKey (num (startLength p.singleton)) = true)
    (ran : p.first h p.hook = some t)
    (failed : p.ops.put t source lengthKey (ArrayCallback.indexValue p.hook.finalSize) =
       some (.typeError,t)) :
    Triggered p h t ∧ Execution p h t := by
  unfold Program.supported at shape
  unfold Triggered
  cases hook : p.hook with
  | getter =>
    rw [hook] at shape lookup ran failed
    obtain ⟨one,method,_⟩ := of_decide_eq_true shape
    rw [one] at size
    obtain ⟨⟨status,g⟩,get,rest⟩ := unpack ran
    cases status with
    | normal v =>
      obtain ⟨⟨result,_⟩,del,eq⟩ := unpack rest
      cases result with
      | normal x =>
        cases x
        cases eq
        obtain ⟨read,_,rfl,body⟩ := saw_getter lookup get
        exact ⟨⟨g,read,body,erased del⟩,
          ArrayEnds.Locked.blocked (removing method size get)
            ArrayEnds.Locked.script_remove del failed⟩
      | _ => cases eq
    | _ => cases rest
  | setter =>
    rw [hook] at shape lookup ran failed
    obtain ⟨empty,method⟩ := of_decide_eq_true shape
    rw [empty] at size
    rw [Program.first] at ran
    cases args : p.values with
    | nil => rw [args] at ran;cases ran
    | cons v rest =>
      cases rest with
      | cons => rw [args] at ran;cases ran
      | nil =>
        rw [args] at ran
        obtain ⟨⟨status,_⟩,set,eq⟩ := unpack ran
        cases status with
        | normal x =>
          cases x
          cases eq
          obtain ⟨write,vec,body⟩ := saw_setter lookup set
          exact ⟨⟨v,rfl,write,body⟩,
            ArrayEnds.Locked.blocked (inserting method size vec)
              ArrayEnds.Locked.script_insert set failed⟩
        | _ => cases eq

theorem ran (ok : p.run h = some t) : Failed p h t := by
  obtain ⟨_,checks,rest⟩ := unpack ok
  obtain ⟨_,before,rest⟩ := unpack rest
  obtain ⟨g,first,rest⟩ := unpack rest
  obtain ⟨⟨result,_⟩,resize,done⟩ := unpack rest
  cases result with
  | typeError =>
    cases done
    obtain ⟨eq,rejected⟩ := refused resize
    cases eq
    obtain ⟨shape,method⟩ := Bool.and_eq_true_iff.mp (guarded checks)
    obtain ⟨lookup,size⟩ := Bool.and_eq_true_iff.mp (guarded before)
    obtain ⟨trigger,executed⟩ := triggered shape lookup size first resize
    exact ⟨checked_get method,trigger,rejected,executed⟩
  | _ => cases done

theorem replayed (ok : Failed p h t) :
    ArrayUpdate.invoke p.ops h ⟨.ends p.method,.object source,p.values⟩ 2 =
      some (.typeError,t) := ArrayUpdate.invoke_iff.mpr ⟨_,ok.2.2.2,Nat.le_refl _⟩
end JsProof.Test262.ArrayHook
