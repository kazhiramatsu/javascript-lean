import Test262IteratorFindEdit

/-!
Project one call and its observations onto a fresh heap. The
callback and the original array have separate identities. This
fragment never inspects rejected objects, including the single
regular expression literal, except through IsCallable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall)
open IteratorCells.Id (source control global mapFn)
open IteratorCells (plain literal realm bad)
open IteratorMutate (setValue put)
open ArrayCallback (Invocation Trail)


def resultKey := key "result"
def calledKey := key "called"
def explicitId := IteratorCells.Id.expected

def Invalid.value : Invalid → V
  | .primitive d => .primitive d
  | _ => .object explicitId

def Task.input : Task → Object
  | .symbol _ => plain.put lengthKey (.fresh (.symbol 13))
  | .maximum n .. => plain.put lengthKey (.fresh (.primitive (.number n)))
  | .invalid .. | .empty .. => literal []
  | .failed xs | .receiver _ _ xs _ | .arguments _ xs .. | .edit xs .. => literal xs

def Task.initial (task : Task) : Memory :=
  let extra := match task with
    | .invalid .array => literal []
    | _ => plain
  let g := match task with
    | .receiver .. => plain.put resultKey (.data .undef true true false)
    | .empty .. => plain.put calledKey (.data (flag false) true true false)
    | _ => plain
  realm task.input (literal []) extra g plain {}

def Task.callback : Task → V
  | .invalid i => i.value
  | _ => .object mapFn

def Task.extra : Task → Option V
  | .receiver _ true .. => some (.object explicitId)
  | _ => none

def Case.request (c : Case) : ArrayCallback.Request :=
  ⟨c.method.op,.object source,c.task.callback,c.task.extra⟩

def This.value : This → V
  | .global => .object IteratorCells.Id.global
  | .explicit => .object explicitId
  | .undef => .undef

def spliceRequest := IteratorMutate.spliceAt (.ofNat 1)

def change (h : Memory) : Change → Option Memory
  | .remove => do
    let (.normal (.object _),t) ← ArrayUpdate.invoke IteratorMutate.edit h spliceRequest 32 | none
    return t
  | .grow appended k updated => do
    let t ← Append.push h source [.primitive appended]
    let (.normal (),u) ← put t source (indexKey k) (.primitive updated) | none
    return u

def edit (h : Memory) (action : Change) (x : V) : Option Memory := do
  let n ← Indexed.size h control
  let chosen := if n = 0 then change h action else some h
  let t ← chosen
  Append.push t control [x]

variable {h z : Memory} {c : Case}

theorem source_bound (task : Task) : task.initial.node source = some task.input := rfl

theorem removed (ok : change h .remove = some z) :
    ∃ target n, ArrayUpdate.Executes IteratorMutate.edit h spliceRequest
      (.normal (.object target),z) n := by
  obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
  cases out with
  | normal v =>
    cases v <;> cases done
    obtain ⟨n,step,_⟩ := ArrayUpdate.invoke_iff.mp hit
    exact ⟨_,n,step⟩
  | _ => cases done

theorem grown {x k v} (ok : change h (.grow x k v) = some z) :
    ∃ u, Append.push h source [.primitive x] = some u ∧
      put u source (indexKey k) (.primitive v) = some (.normal (),z) := by
  obtain ⟨u,pushed,rest⟩ := unpack ok
  obtain ⟨⟨out,_⟩,wrote,done⟩ := unpack rest
  cases out with
  | normal token => cases token;cases done;exact ⟨u,pushed,wrote⟩
  | _ => cases done

theorem edited {action x} (ok : edit h action x = some z) :
    ∃ n t, Indexed.size h control = some n ∧
      (if n = 0 then change h action else some h) = some t ∧
      Append.push t control [x] = some z := by
  obtain ⟨n,size,rest⟩ := unpack ok
  obtain ⟨t,update,log⟩ := unpack rest
  exact ⟨n,t,size,update,log⟩
end JsProof.Test262.IteratorFind
