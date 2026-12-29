import Test262IteratorZipRun

/-!
A Script trace contains one actual helper resumption per source request.
The trace retains the exact answer observed by the source checks. A
nested assertion failure poisons the final machine even if a pending
throw masks a later abrupt close.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

inductive Completed (w : ProgramState) : Action → ProgramState → Prop where
  | acquire (installed : IteratorDraft.Installed (method input.keyed))
      (opened : start input w.heap = some t) : Completed w (.start input) t
  | invoke (resolved : invokes w.heap q = true)
      (ran : Zip.Resumed (machine w) w.lanes w.heap q result)
      (expected : accepts check result.answer = true) :
      Completed w (.request q check) (update w result)
  | reset : Completed w .reset {w with heap := save w.heap {data w.heap with log := []}}
  | count (ok : (data w.heap).returns = n) : Completed w (.count n) w
  | trace (ok : (data w.heap).log.reverse = effects) : Completed w (.trace effects) w

inductive Trace : List Action → ProgramState → ProgramState → Prop where
  | done (valid : (data w.heap).invalid = false) : Trace [] w w
  | more : Completed w a u → Trace xs u t → Trace (a::xs) w t

variable {w t : ProgramState} {x : Action} {xs : List Action}

theorem command_iff : command w x = some t ↔ Completed w x t := by
  constructor
  · intro ok
    cases x with
    | start => exact .acquire (IteratorDraft.installed _) ok
    | reset => cases ok; exact .reset
    | trace =>
      rw [command] at ok
      split at ok
      next good => cases ok; exact .trace good
      next => cases ok
    | count =>
      rw [command] at ok
      split at ok
      next good => cases ok; exact .count good
      next => cases ok
    | request q check =>
      obtain ⟨_,p,ok⟩ := unpack ok
      obtain ⟨result,ran,ok⟩ := unpack ok
      obtain ⟨_,expected,eq⟩ := unpack ok
      cases eq
      exact .invoke (guarded p) (Zip.resume_iff.mp ran) (guarded expected)
  · intro step
    cases step with
    | acquire _ opened => exact opened
    | reset => rfl
    | count ok | trace ok => rw [command,ite_eq_left ok]
    | invoke hit ran check =>
      rw [command,hit]
      dsimp only [guard,bind,Option.bind]
      rw [Zip.resume_iff.mpr ran]
      dsimp only
      rw [check]
      rfl

theorem trace_iff : run xs w = some t ↔ Trace xs w t := by
  constructor
  · induction xs generalizing w with
    | nil =>
      rw [run]
      cases valid : (data w.heap).invalid with
      | true => intro bad; cases bad
      | false => intro eq; cases eq; exact .done valid
    | cons _ _ ih =>
      intro ok
      obtain ⟨_,a,b⟩ := unpack ok
      exact .more (command_iff.mp a) (ih b)
  · intro trace
    induction trace with
    | done valid => rw [run,valid]; rfl
    | more head _ ih => rw [run,command_iff.mpr head]; exact ih

theorem Trace.unique {u : ProgramState} (left : Trace xs w t) (right : Trace xs w u) :
    t = u := Option.some.inj ((trace_iff.mpr left).symm.trans (trace_iff.mpr right))

theorem Trace.valid (trace : Trace xs w t) : (data t.heap).invalid = false := by
  induction trace with
  | done good => exact good
  | more _ _ ih => exact ih

end JsProof.Test262.IteratorZip
