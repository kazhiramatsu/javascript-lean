import FlowDynamicOptionCall
import Test262DynamicOptionInterrupt

/-!
Three distinct boundaries of import(specifier, options).
An interrupted options expression does not allocate a promise. A failed
conversion allocates one but never invokes the host. Only a successful
dispatch adds a host request to the existing history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

open Interrupt (Store Exit Driver)

def perform {W : Type} (c : Call) : Code W DynamicOption.Outcome :=
  (isolate (realm c.options) (invoke c)).bind fun r => .done (snapshot r)

theorem perform_eq {W : Type} (c : Call) (w : W) :
    effect (perform c) w = c.evaluate.map (fun r => (r,w)) := by
  rw [perform,Flow.Linear.sequence,Flow.Linear.isolate_eq,← invoke_eq,result]
  cases effect (invoke c) (realm c.options) <;> rfl

def record (action : DynamicOption.Action) : Code Store Interrupt.Result :=
  match action with
  | .reject reason => .done (.normal (.reject reason))
  | .request name attrs => .read fun s =>
      .write {s with calls := s.calls ++ [(name,attrs)]} (.done (.normal action))

def continueWith (spec : Specifier) : Except Exit Options → Code Store Interrupt.Result
  | .error exit => .done (.abrupt exit)
  | .ok o => .read fun s => .write {s with fresh := s.fresh + 1} <|
      (perform ⟨spec,o⟩).bind fun out => record out.1

theorem continue_eq (spec : Specifier) (o : Except Exit Options) (s : Store) :
    effect (continueWith spec o) s = Interrupt.continueWith s spec o := by
  cases o with
  | error => rfl
  | ok opt =>
    rw [continueWith,effect,effect,Flow.Linear.sequence,perform_eq,Interrupt.continueWith]
    rcases Call.evaluate ⟨spec,opt⟩ with _|⟨a,log⟩
    · rfl
    · cases a <;> rfl

variable {c : Call} {s : Store} {log : Log} {reason : Reason}

theorem rejected (run : Trace c (.reject reason,log)) :
    Runs machine (continueWith c.specifier (.ok c.options)) s (.normal (.reject reason))
      {s with fresh := s.fresh + 1} := by
  rw [Flow.Linear.runs_iff,continue_eq]
  exact Interrupt.rejected (evaluated.mpr (trace_iff.mp run))

theorem requested {name : Values.Text} {attrs : List (Values.Text × Values.Text)}
    (run : Trace c (.request name attrs,log)) :
    Runs machine (continueWith c.specifier (.ok c.options)) s (.normal (.request name attrs))
      {s with fresh := s.fresh + 1,calls := s.calls ++ [(name,attrs)]} := by
  rw [Flow.Linear.runs_iff,continue_eq]
  exact Interrupt.sent (evaluated.mpr (trace_iff.mp run))

def sequenceTail (spec : Specifier) (answer : Except Exit Options) : Code Store Interrupt.Result :=
  (continueWith spec answer).bind fun r => match r with
    | .abrupt _ => .done r
    | .normal _ => .read fun w => .write {w with after := w.after + 1} (.done r)

theorem sequence_eq (spec : Specifier) (answer : Except Exit Options) (s : Store) :
    effect (sequenceTail spec answer) s = Interrupt.sequenceTail s spec answer := by
  rw [sequenceTail,Flow.Linear.sequence,continue_eq,Interrupt.sequenceTail]
  rcases Interrupt.continueWith s spec answer with _|⟨r,t⟩
  · rfl
  · cases r <;> rfl

def interrupt (d : Driver) (spec : Specifier) : Code Store Interrupt.Result :=
  .read fun s => .write (Interrupt.begin s) <| .read fun _ =>
    fetch d.resume (sequenceTail spec)

theorem interrupt_eq (d : Driver) (spec : Specifier) (s : Store) :
    effect (interrupt d spec) s = d.run s spec := by
  rw [interrupt,effect,effect,effect,Interrupt.Driver.run]
  dsimp only
  rcases d.resume with _|r
  · rfl
  · exact sequence_eq _ _ _

theorem interrupted (d : Driver) (spec : Specifier) (s : Store) :
    Runs machine (interrupt d spec) s (.abrupt d.exit) (Interrupt.begin s) :=
  Flow.Linear.runs_iff.mpr ((interrupt_eq _ _ _).trans (Interrupt.effect d s spec))

end JsProof.Test262.DynamicOptionComposition
