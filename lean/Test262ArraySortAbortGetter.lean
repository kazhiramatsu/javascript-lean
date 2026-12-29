import Test262ArraySortAbortThrow

/-!
A read failure on the first indexed access is unconditional. The
copy has already been allocated. The first getter throws a fresh
error and the callback assignment is unreachable. The other
borrowed form runs three receiver-checked getter bodies with push
effects before entering the comparator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)
open ArrayCopy (testProto)
open ArrayPrepare (exception)
open ArrayEdge (pushId)
open ArraySortHooks (Reads)
open Iteration
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000

def allocated := (fresh.allocate (Arrays.build (some arrayProto) 1 [])).2

def failurePlan : ArraySort.Plan :=
  ⟨.toSorted,source,fresh.nodes.length,1,(fun _ => none)⟩

theorem setup :
    ArraySort.prepare (operations trap) fresh borrowed.request =
      some (.normal failurePlan,allocated) := by kernel_rfl

theorem getterFailure : Get trap allocated source (indexKey 0) (.object source)
    allocated.nodes.length (ArrayCopy.raise testProto allocated) := get_iff.mpr (by kernel_rfl)

theorem readAbort : ArraySort.Executes (operations trap) fresh borrowed.request
    (ArrayCopy.raise testProto allocated) 1 := by
  refine .readThrown setup (.thrown (by decide) ?_)
  have first := get_iff.mp getterFailure
  rw [ArraySort.advance]
  change (Objects.get trap allocated source (indexKey 0) (.object source) allocated.nodes.length).map _ = _
  rw [first]
  rfl

theorem atFirst {t : Memory} (observed : Failed t) : t = (exception testProto allocated).2 := by
  obtain ⟨_,_,_,exec,_⟩ := observed
  exact congrArg Prod.snd (ArraySort.Executes.deterministic exec readAbort)

def log (h : Memory) (n : Nat) : Option Memory := do
  guard (checkedField h control (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h
    ⟨.ends .push,.object control,[num n]⟩ 2 | none
  return t

def Logged (h : Memory) (n : Nat) (t : Memory) :=
  Reads h control (key "push") (.object pushId) ∧
  ∃ v work, ArrayUpdate.Executes IteratorMutate.edit h
    ⟨.ends .push,.object control,[num n]⟩ (.normal v,t) work ∧ work ≤ 2

theorem logged {h n t} (ok : log h n = some t) : Logged h n t := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨r,u⟩,ran,done⟩ := unpack rest
  cases r with
  | normal v => cases done;exact ⟨checked_get (guarded found),v,ArrayUpdate.invoke_iff.mp ran⟩
  | _ => cases done

def observer : Object :=
  let o := plain.put lengthKey (.fresh (num 3))
  let o := o.put (indexKey 0) (.accessor (some 26) none true true)
  let o := o.put (indexKey 1) (.accessor (some 27) none true true)
  o.put (indexKey 2) (.accessor (some 28) none true true)

def origin := ArrayCopy.initial .sorted observer (literal []) plain

def Observers.select (p : Observers) : Nat → Option ReaderSlot
  | 26 => some p.a
  | 27 => some p.b
  | 28 => some p.c
  | _ => none

def Observers.calls (p : Observers) : Calls State := fun fn self args h =>
  if self = .object source ∧ args = [] then
    match p.select fn with
    | some q => match log h q.logged with
      | some t => (.normal (num q.returned),t)
      | none => ArrayCopy.unknown h
    | none => ArrayCopy.unknown h
  else ArrayCopy.unknown h

theorem Observers.called {p : Observers} {fn self args h v t}
    (ok : p.calls fn self args h = (.normal v,t)) :
    self = .object source ∧ args = [] ∧ ∃ q, p.select fn = some q ∧
      Logged h q.logged t ∧ v = num q.returned := by
  rw [calls] at ok
  by_cases matchArgs : self = .object source ∧ args = []
  · rw [ite_eq_left matchArgs] at ok
    cases selected : p.select fn with
    | none => rw [selected] at ok;cases ok
    | some q =>
      simp only [selected] at ok
      cases ran : log h q.logged with
      | none => rw [ran] at ok;cases ok
      | some u =>
        rw [ran] at ok
        cases ok
        exact ⟨matchArgs.1,matchArgs.2,q,rfl,logged ran,rfl⟩
  · rw [ite_eq_right matchArgs] at ok
    cases ok
end JsProof.Test262.ArraySortAbort
