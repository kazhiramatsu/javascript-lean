import FlowModuleAwait
import Test262ModuleExec

/-!
Execute individual module operations. Prefix events accumulate on the
actual store. An abrupt result leaves the suffix entirely unexecuted,
even when that suffix contains unsupported operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleExecComposition
open Modules (Host Event)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Code := Flow.Linear.Code (List Event)

def resume (pre : List Event) (init : Option Modules.Await.Wait) : Code Modules.Result :=
  (wait init).bind fun r => .done (Modules.settle pre r)

def perform (host : Host) : Modules.Op → Code Modules.Result
  | .start name => .done ⟨[.started name],none⟩
  | .blocked => .blocked "unsupported module operation"
  | .raise e => .done ⟨[.thrown e],some e⟩
  | .awaitResult reason => resume [] (Modules.Await.immediate reason)
  | .awaitThen e => resume [] (Modules.Await.chained e)
  | .dynamic request => .read fun _ => fetch (host request) fun child =>
    resume (.dynamic request.name :: child.trace) (Modules.Await.immediate child.error)

def program (host : Host) : List Modules.Op → Code (Option Runtime.Error)
  | [] => .done none
  | op :: rest => (perform host op).bind fun result =>
    .read fun log => .write (log ++ result.trace) <|
      match result.error with
      | some e => .done (some e)
      | none => program host rest

theorem resume_eq (pre : List Event) (init : Option Modules.Await.Wait) (s : List Event) :
    effect (resume pre init) s =
      (Modules.Await.wait init).map fun r => (Modules.settle pre r,s) := by
  rw [resume,Flow.Linear.sequence,wait_eq]
  cases Modules.Await.wait init <;> rfl

theorem perform_eq (host : Host) (op : Modules.Op) (s : List Event) :
    effect (perform host op) s = (Modules.perform host op).map fun r => (r,s) := by
  cases op with
  | start | blocked | raise => rfl
  | awaitResult reason =>
    rw [perform,resume_eq,Modules.perform]
    cases Modules.Await.wait (Modules.Await.immediate reason) <;> rfl
  | awaitThen e =>
    rw [perform,resume_eq,Modules.perform]
    cases Modules.Await.wait (Modules.Await.chained e) <;> rfl
  | dynamic req =>
    rw [perform,effect,Modules.perform]
    cases host req with
    | none => rfl
    | some child =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      rw [resume_eq]
      cases Modules.Await.wait (Modules.Await.immediate child.error) <;> rfl

theorem program_eq (host : Host) (ops : List Modules.Op) (s : List Event) :
    effect (program host ops) s =
      (Modules.execute host ops).map fun r => (r.error,s ++ r.trace) := by
  induction ops generalizing s with
  | nil =>
    change some (none,s) = some (none,s ++ [])
    rw [List.append_nil]
  | cons op ops ih =>
    rw [program,Flow.Linear.sequence,perform_eq,Modules.execute]
    rcases Modules.perform host op with _|⟨trace,_|e⟩
    · rfl
    · change effect (program host ops) (s ++ trace) = _
      rw [ih]
      cases Modules.execute host ops with
      | none => rfl
      | some r =>
        change some (r.error,(s ++ trace) ++ r.trace) = some (r.error,s ++ (trace ++ r.trace))
        rw [List.append_assoc]
    · rfl

def Trace (host : Host) (ops : List Modules.Op) (r : Modules.Result) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program host ops) [])
    (Flow.VM.start (.done r.error) r.trace)

theorem trace_iff {host : Host} {ops : List Modules.Op} {r : Modules.Result} :
    Trace host ops r ↔ Modules.Executes host ops r := by
  rw [Trace,Flow.Linear.trace_iff,program_eq,← Modules.execute_iff]
  cases Modules.execute host ops with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some b =>
    cases b
    cases r
    constructor <;> intro eq <;> cases eq <;> rfl

theorem raises (host : Host) (e : Runtime.Error) (tail : List Modules.Op) :
    Trace host (.raise e :: tail) ⟨[.thrown e],some e⟩ :=
  trace_iff.mpr (Modules.first_failure ..)

theorem awaited (host : Host) (e : Runtime.Error) (tail : List Modules.Op) :
    Trace host (.awaitThen e :: tail)
      ⟨[.reaction (.callback 1 e),.reaction (.assimilate 1 2),.reaction (.forward 1),
        .reaction .resume],some e⟩ :=
  trace_iff.mpr (Modules.awaited_failure ..)

theorem append (host : Host) (ops more : List Modules.Op) (s : List Event) :
    effect (program host (ops ++ more)) s =
      effect ((program host ops).bind fun
        | some e => .done (some e)
        | none => program host more) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [Flow.Linear.sequence,List.cons_append,program,program,Flow.Linear.sequence,
      Flow.Linear.sequence,perform_eq]
    rcases Modules.perform host op with _|⟨trace,_|e⟩
    · rfl
    · specialize ih (s ++ trace)
      rw [Flow.Linear.sequence] at ih
      exact ih
    · rfl

end JsProof.Test262.ModuleExecComposition
