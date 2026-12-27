import Test262PromiseIdentityDeferred
import Test262PromiseIdentityContext
import Test262PromiseIdentityCustom

/-!
The source comparison observes the pre-job result. A failed source assertion cannot yield either a passing certificate or a host diagnosis. The prediction gives the entire post-state for each admitted syntax tree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Heap Val ctorKey thenKey target builtin initialArg otherArg)
open Values (Datum)

def later : List PromiseLift.Event :=
  [.read ctorKey source,.read thenKey source,
   .invoke builtin source [.object initialArg,.object otherArg],.read ctorKey source]

theorem failed_job (x : Datum) (bad : x ≠ .undef) :
    let t := rejected x
    drain (schedule x) = some t ∧ t.heap.extra.trace = later ∧
    t.heap.extra.ledger.queue = [] ∧ t.heap.extra.ledger.unhandled = [1] ∧
    t.heap.extra.ledger.lookup 0 = some (.pending []) ∧
    ∃ id, t.typeError = some id ∧ (schedule x).heap.node id = none ∧
      t.heap.node id = some {} ∧
      t.heap.extra.ledger.lookup 1 = some (.settled (.rejected (.object id))) :=
  ⟨invalid x bad,rfl,rfl,rfl,rfl,_,rfl,rfl,rfl,rfl⟩

theorem linked_job :
    let m := forwarded.heap.extra.ledger
    drain (schedule .undef) = some forwarded ∧ forwarded.heap.extra.trace = later ∧
    m.fresh = 3 ∧ m.queue = [] ∧ m.unhandled = [] ∧
    m.lookup 0 = some (.pending [link]) ∧ m.lookup 1 = some (.pending []) ∧
    m.lookup 2 = some (.pending []) :=
  ⟨fallback,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def matchesIdentity (expected : Bool) (s : Started) : Bool :=
  match s.answer with
  | .normal (.object id) => (id == target) == expected
  | _ => false

inductive Observation where
  | contexts (heap : Heap)
  | custom (localState : Local) (heap : Heap)
  | identity (initialState : Started) (endState : End)
  deriving Repr

def Observation.heap : Observation → Heap
  | .contexts h | .custom _ h => h
  | .identity _ t => t.heap

def claims (s : Local) (checks : List Claim) :=
  !checks.isEmpty && checks.all (Claim.holds s)

def guarded {α : Type} (ok : Bool) (x : α) := if ok then some x else none

def File.run : File → Option Observation
  | .contexts code => do
    let h ← PromiseIdentity.contexts (initial true) code
    guarded (!code.isEmpty) (.contexts h)
  | .custom body tests => do
    let (s,h) ← called body
    guarded (claims s tests) (.custom s h)
  | .identity x same => do
    let s ← launch x
    if matchesIdentity same s then
      return .identity s (← drain s)
    else none

def finalState : Datum → End
  | .undef => forwarded
  | x => rejected x

def File.predicted : File → Observation
  | .contexts code => .contexts (current (latest none code))
  | .custom body _ =>
    let t := PromiseIdentity.custom {} beforeCall body
    .custom t.1 t.2
  | .identity .native _ => .identity ⟨readState .native,.normal source,none⟩ ⟨readState .native,none⟩
  | .identity (.replacement d) _ => .identity (schedule d) (finalState d)

def File.asserted : File → Bool
  | .contexts code => !code.isEmpty
  | .custom body tests => claims (PromiseIdentity.custom {} beforeCall body).1 tests
  | .identity .native same => same
  | .identity (.replacement _) same => !same

def File.lateError : File → Bool
  | .identity (.replacement .undef) _ => false
  | .identity (.replacement _) _ => true
  | _ => false

theorem final_state (d : Datum) : drain (schedule d) = some (finalState d) := by
  cases d <;> first | exact fallback | exact invalid _ (by intro bad; cases bad)

theorem File.exact_run (f : File) : f.run = guarded f.asserted f.predicted := by
  cases f with
  | contexts code =>
    have done : PromiseIdentity.contexts (initial true) code = some (current (latest none code)) := all_contexts none code
    rw [run,done]
    rfl
  | custom body tests => rw [run,direct_call]; rfl
  | identity x same =>
    cases x with
    | native => rw [run,native_start]; cases same <;> rfl
    | replacement d =>
      rw [run,stored_start]
      cases same
      · change (drain (schedule d)).bind _ = _
        rw [final_state]
        rfl
      · rfl

end JsProof.Test262.PromiseIdentity
