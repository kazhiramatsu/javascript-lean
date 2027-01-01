import FlowLinearIsolate
import Test262PromiseExecutorConstructor

/-!
Execute the body supplied to a constructor invoking the capability
executor. The initial call with two undefined arguments leaves both
slots writable. A later failed invocation still leaves a log entry.
Final callability checks only run after the body has finished.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseExecutorComposition
open PromiseExecutor
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def body : Body → Code Snapshot (Option Failure)
  | [] => .read fun s => .done s.cells.validate
  | .append text :: xs => .read fun s => .write (s.append text) (body xs)
  | .invoke args :: xs =>
    .read fun s => .write (s.log args) <|
      match s.cells.guardWrite with
      | none => .write (s.store args) (body xs)
      | some err => .done (some err)

def pack (r : Option Failure × Snapshot) : PromiseExecutor.Completion := ⟨r.2,r.1⟩

theorem body_eq (xs : Body) (s : Snapshot) :
    effect (body xs) s = some ((runBody s xs).error,(runBody s xs).state) := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | append text => exact ih (s.append text)
    | invoke a =>
      rw [body,effect,effect,runBody]
      cases s.cells.guardWrite with
      | none => exact ih (s.store a)
      | some => rfl

theorem body_iff {s : Snapshot} {xs : Body} {r : PromiseExecutor.Completion} :
    Flow.VM.Trace expansion (Flow.VM.start (body xs) s)
      (Flow.VM.start (.done r.error) r.state) ↔ Evaluate s xs r := by
  rw [Flow.Linear.trace_iff,body_eq,←runBody_iff]
  exact ⟨fun e => congrArg pack (Option.some.inj e),fun e =>
    congrArg (fun z : PromiseExecutor.Completion => some (z.error,z.state)) e⟩

theorem prefix_run {s : Snapshot} {xs : Body} (ok : Writable s xs) (ys : Body) :
    Flow.VM.Trace expansion (Flow.VM.start (body (xs ++ ys)) s)
      (Flow.VM.start (body ys) (commit s xs)) := by
  induction xs generalizing s with
  | nil => exact .refl
  | cons op xs ih =>
    cases op with
    | append t => exact .next rfl (.next rfl (ih (s := s.append t) ok))
    | invoke a =>
      rw [List.cons_append,body]
      refine .next (d := Flow.VM.start (.write (s.log a) (.write (s.store a)
        (body (xs ++ ys)))) s) ?_ (.next rfl (.next rfl (ih ok.2)))
      rw [Flow.VM.start,Flow.VM.step,s.cells.writable.mpr ok.1]
      rfl

theorem ready_iff (xs : Body) :
    (∃ t, Flow.VM.Trace expansion (Flow.VM.start (body xs) {})
      (Flow.VM.start (.done none) t)) ↔ Ready (inputs xs) := by
  rw [← accepts]
  constructor
  · rintro ⟨t,h⟩
    exact congrArg PromiseExecutor.Completion.error ((body_iff (r := ⟨t,none⟩)).mp h).exec
  · intro ok
    exact ⟨(runBody {} xs).state,Flow.Linear.trace_iff.mpr (by rw [body_eq,ok])⟩

def construct {W : Type} (xs : Body) : Code W PromiseExecutor.Completion :=
  (isolate {} (body xs)).bind fun result => .done (pack result)

theorem construct_eq {W : Type} (xs : Body) (s : W) :
    effect (construct xs) s = some (runBody {} xs,s) := by
  rw [construct,Flow.Linear.sequence,Flow.Linear.isolate_eq,body_eq]
  rfl

end JsProof.Test262.PromiseExecutorComposition
