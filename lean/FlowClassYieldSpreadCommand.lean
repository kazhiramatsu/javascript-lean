import FlowClassYieldSpreadProbe
import FlowClassBatches

/-! A next call evaluates its operand, resumes the saved generator,
    allocates a fresh iterator result and only then writes an alias. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def assign (declare : Bool) (x : String) (v : V) : Code State Unit :=
  .read fun s =>
  insist (!s.blocked.contains x && (s.lookup x).isNone == declare) <|
  if declare then .write {s with slots := (x,v) :: s.slots} (.done ())
  else .write {s with slots := s.slots.map fun p => if p.1 == x then (x,v) else p} (.done ())

theorem assign_effect (declare x v s) :
    effect (assign declare x v) s = (s.assign declare x v).map fun t => ((),t) := by
  rw [assign,effect,State.assign]
  cases (!s.blocked.contains x && (s.lookup x).isNone == declare) <;> cases declare <;> rfl

def keep (i : ObjectId) : Driver → Code State Unit
  | .ignore => .done ()
  | .save declare x => assign declare x (.object i)

theorem keep_effect (i target s) :
    effect (keep i target) s = (Driver.keep s i target).map fun t => ((),t) := by
  cases target with
  | ignore => rfl
  | save declare x => exact assign_effect declare x _ _

def command : Command → Code State (List Event)
  | .next target arg => (input arg).bind fun a =>
    .read fun s =>
    (isolate a.2 (tick s.body s.count s.status a.1)).bind fun result =>
    (emit (fun t => t.record result.1)).bind fun i =>
    (keep i target).bind fun _ =>
      .done [.next a.1 i result.1.segment.value result.1.segment.done]
  | .alias x t => (term t).bind fun v =>
    (assign true x v).bind fun _ => .done []
  | .test t => (verify t).bind fun e => .done [e]

theorem command_effect (c s) : effect (command c) s = step s c := by
  cases c with
  | next target arg =>
    rw [command,sequence,input_effect,step]
    cases Input.eval s arg with
    | none => rfl
    | some a =>
      rcases a with ⟨v,d⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
      rw [sequence,isolate_eq,tick_effect]
      cases next s.body d s.count s.status v with
      | none => rfl
      | some r =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        rw [sequence,Flow.Linear.emit_effect]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,keep_effect]
        cases Driver.keep (s.record r).2 (s.record r).1 target <;> rfl
  | alias x t =>
    rw [command,sequence,term_effect,step]
    cases Term.eval s t with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,assign_effect]
      cases s.assign true x v <;> rfl
  | test t =>
    rw [command,sequence,verify_effect,step]
    cases Test.check s t <;> rfl

def drive := Flow.Batches.compile command

theorem drive_effect (cs s) : effect (drive cs) s = execute s cs := by
  unfold drive
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [Flow.Batches.compile,sequence,command_effect,execute]
    cases step s c with
    | none => rfl
    | some pair =>
      rcases pair with ⟨es,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases execute t cs <;> rfl

open Flow.VM (Trace start)
open Flow.Linear (expansion)
theorem drive_trace {cs s es t} :
    Trace expansion (start (drive cs) s) (start (.done es) t) ↔ Ran s cs (es,t) := by
  rw [Flow.Linear.trace_iff,drive_effect,execute_iff]

theorem drive_append {xs ys s es t} :
    Trace expansion (start (drive (xs ++ ys)) s) (start (.done es) t) ↔
      ∃ a u b, Ran s xs (a,u) ∧ Ran u ys (b,t) ∧ es = a ++ b := by
  rw [drive,Flow.Batches.trace_append]
  constructor
  · rintro ⟨a,u,b,one,two,rfl⟩
    exact ⟨a,u,b,drive_trace.mp one,drive_trace.mp two,rfl⟩
  · rintro ⟨a,u,b,one,two,rfl⟩
    exact ⟨a,u,b,drive_trace.mpr one,drive_trace.mpr two,rfl⟩

end JsProof.Test262.YieldSpread.YieldFlow
