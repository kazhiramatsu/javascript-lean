import Test262ArraySortInvalidInvocations

/-!
The loop induction includes each successful binary64 bound test,
the final false test, a checked argument vector lookup, both throws
in order, and the binary64 postincrement. Completeness of the statement
list is independent of the rendering of the regular expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

theorem negated {b : Bool} (ok : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases ok

theorem checked_loop {p : Program} {length i : Nat} {xs : List Arg}
    (size : Reads p.initial vectorId lengthKey (num length))
    (ok : loop p.initial length i xs = true) (render direct indirect : Text) :
    Loop p render direct indirect length i xs := by
  induction xs generalizing i with
  | nil =>
    apply Loop.stop size
    exact negated ok
  | cons a rest ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,inc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,msg⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨test,read⟩ := Bool.and_eq_true_iff.mp ok
    cases spelling : a.fragment with
    | none => rw [spelling] at msg; cases msg
    | some f =>
      exact .step size test (checked_get read) (described spelling render)
        (.more (failure bad p false) (.more (failure bad p true) .endOf))
        (of_decide_eq_true inc) (ih tail)

def Program.check (p : Program) : Body → Bool
  | .fixed xs => !xs.isEmpty && fixed xs
  | .each xs .. => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) &&
      checkedField p.initial vectorId lengthKey (num xs.length) &&
      loop p.initial xs.length 0 xs

def Program.Assertions (p : Program) : Body → Prop
  | .fixed xs => xs.isEmpty = false ∧ Trials p xs
  | .each xs yes no => xs.isEmpty = false ∧ xs.length ≤ Arrays.maxLength ∧
      ∀ render, Loop p render yes no xs.length 0 xs

theorem assertions {p : Program} {body} (ok : p.check body = true) :
    p.Assertions body := by
  cases body with
  | fixed xs =>
    obtain ⟨someRows,ok⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨negated someRows,checked_fixed p ok⟩
  | each xs yes no =>
    obtain ⟨ok,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨someRows,bound⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨negated someRows,of_decide_eq_true bound,
      fun render => checked_loop (checked_get len) done render yes no⟩

theorem every_attempt {p : Program} {xs : List Trial}
    (ok : Trials p xs) {q} (member : q ∈ xs) :
    p.Failed q.borrowed q.arg := by
  induction ok with
  | endOf => cases member
  | more hit _ ih =>
    rcases List.mem_cons.mp member with rfl|rest
    · exact hit
    · exact ih rest

theorem every_pair {p : Program} {render direct indirect length i xs}
    (ok : Loop p render direct indirect length i xs) {a} (member : a ∈ xs) :
    p.Failed false a ∧ p.Failed true a := by
  induction ok with
  | stop => cases member
  | step _ _ _ _ both _ _ ih =>
    rcases List.mem_cons.mp member with rfl|rest
    · cases both with
      | more first second =>
        cases second with
        | more last _ => exact ⟨first,last⟩
    · exact ih rest
end JsProof.Test262.ArraySortInvalid
