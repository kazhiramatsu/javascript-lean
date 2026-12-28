import Test262IteratorCopyTarget

/-!
Match only the requested exception class and checked counter.
Preserve the first failing operation and full resulting heap in the
derivation. Unknown callbacks and budget exhaustion are rejected.
Repeated attempts cannot communicate except through the inert source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


abbrev ResultState := ArrayFrom.End State

def counterOK (a : Attempt) (h : Memory) :=
  decide (h.extra.count = a.count.map Counter.expected)

def errorOK (expected : Error) (z : ResultState) : Bool :=
  match expected,z.status with
  | .typeError,.typeError => true
  | .testError,.throwValue (.object i) =>
    decide (z.heap.extra.error = some i ∧ z.heap.node i = some {prototype:=some Id.errorProto})
  | _,_ => false

def observation (a : Attempt) (z : ResultState) : Bool :=
  !z.heap.extra.bad && (counterOK a z.heap && (errorOK a.expect z &&
    decide (z.heap.node Id.src = some (source a.source))))

def Attempt.check (a : Attempt) := a.run.any (observation a)

structure Verified (a : Attempt) (z : ResultState) : Prop where
  derivation : ArrayFrom.Runs a.context (ops a) (initial a) .start z
  supported : z.heap.extra.bad = false
  counter : z.heap.extra.count = a.count.map Counter.expected
  error : errorOK a.expect z = true
  preserved : z.heap.node Id.src = some (source a.source)

variable {a : Attempt} {z : ResultState} {p : Program}

theorem observed_iff : observation a z = true ↔
    z.heap.extra.bad = false ∧ z.heap.extra.count = a.count.map Counter.expected ∧
      errorOK a.expect z = true ∧ z.heap.node Id.src = some (source a.source) := by
  rw [observation,counterOK,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

theorem correct : a.check = true ↔ ∃ z, a.run = some z ∧ Verified a z := by
  constructor
  · intro ok
    rw [Attempt.check] at ok
    cases ran : a.run with
    | none => rw [ran] at ok;cases ok
    | some z =>
      rw [ran] at ok
      obtain ⟨support,counter,err,src⟩ := observed_iff.mp
        (show observation a z = true from ok)
      exact ⟨_,rfl,ArrayFrom.sound ran,support,counter,err,src⟩
  · rintro ⟨z,ran,done⟩
    rw [Attempt.check,ran]
    exact observed_iff.mpr ⟨done.supported,done.counter,done.error,done.preserved⟩

theorem Verified.unique {other : ResultState} (x : Verified a z) (y : Verified a other) :
    z = other := x.derivation.unique y.derivation

theorem Verified.type_error (done : Verified a z) (eq : a.expect = .typeError) :
    z.status = .typeError := by
  have ok := done.error
  rw [eq] at ok
  unfold errorOK at ok
  cases status : z.status <;> rw [status] at ok <;> first | rfl | cases ok

theorem Verified.test_error (done : Verified a z) (eq : a.expect = .testError) :
    ∃ i, z.status = .throwValue (.object i) ∧ z.heap.extra.error = some i ∧
      z.heap.node i = some {prototype:=some Id.errorProto} := by
  have ok := done.error
  rw [eq] at ok
  unfold errorOK at ok
  cases status : z.status with
  | normal | typeError => rw [status] at ok;cases ok
  | throwValue v =>
    cases v with
    | primitive | symbol => rw [status] at ok;cases ok
    | object i =>
      rw [status] at ok
      exact ⟨_,rfl,of_decide_eq_true ok⟩

def Program.both (p : Program) := !p.attempts.isEmpty && p.attempts.all Attempt.check

def Passed (p : Program) : Prop :=
  p.attempts ≠ [] ∧ ∀ a ∈ p.attempts, ∃ z, a.run = some z ∧ Verified a z

theorem check_iff : p.both = true ↔ Passed p := by
  rw [Program.both,Bool.and_eq_true,Values.checked_all,Passed]
  constructor
  · rintro ⟨someWork,ok⟩
    refine ⟨?_,fun a mem => correct.mp (ok a mem)⟩
    intro empty;rw [empty] at someWork;cases someWork
  · rintro ⟨nonempty,all⟩
    refine ⟨?_,fun a mem => correct.mpr (all a mem)⟩
    cases eq : p.attempts with
    | nil => exact False.elim (nonempty eq)
    | cons => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.IteratorCopy
