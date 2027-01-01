import FlowClassEvalInspect

/-!
The marker after construction is sampled before any public access.
A failed constructor bypasses inspection. The resulting trace is
available to the driver and to a continuation in the same machine.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FieldFlow
open Values Objects FieldEval
open Flow (Plan Runs)

variable {p : FieldEval.Program} {t : Bool} {trace : Trace p.decl.init}

def continueWith (p : FieldEval.Program) (created : Reply p.decl.init FieldEval.Slot) :
    Step p.decl.init (Option Datum) :=
  next (.done created) (fun slot => inspect p.decl slot p.driver.select)

theorem continue_iff {created : Reply p.decl.init FieldEval.Slot}
    {out : Reply p.decl.init (Option Datum)} :
    Runs (machine p.setup p.decl.init) (continueWith p created) created.flag out t ↔
      created.bind (fun slot b => FieldEval.inspect p.setup p.decl slot b p.driver.select) =
        some out ∧ out.flag = t := by
  rw [continueWith,next,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp first
    cases created with
    | normal slot => exact (inspect_iff _ _ _).mp last
    | typeError | syntaxError => exact done_iff.mp last
  · intro ok
    refine ⟨_,_,.done,?_⟩
    cases created with
    | normal slot => exact (inspect_iff _ _ _).mpr ok
    | typeError | syntaxError => exact done_iff.mpr ok

def driver (p : FieldEval.Program) : Code p.decl.init (Trace p.decl.init) :=
  (construct p.decl).bind fun created =>
    (continueWith p created).bind fun out => .done ⟨created.flag,out⟩

theorem driver_iff :
    Runs (machine p.setup p.decl.init) (driver p) false trace t ↔
      p.run = some trace ∧ trace.last.flag = t := by
  rw [driver,Runs.bind_iff,FieldEval.Program.run]
  constructor
  · rintro ⟨created,u,issued,tail⟩
    obtain ⟨first,rfl⟩ := (construct_iff p.decl).mp issued
    change FieldEval.construct p.setup p.decl = some created at first
    obtain ⟨out,v,observed,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨second,rfl⟩ := continue_iff.mp observed
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    dsimp only [Option.bind_eq_bind]
    rw [first]
    dsimp only [Option.bind_some]
    rw [second]
    exact ⟨rfl,rfl⟩
  · rintro ⟨run,same⟩
    obtain ⟨created,first,rest⟩ := splitBind run
    obtain ⟨out,second,done⟩ := splitBind rest
    cases done
    exact ⟨created,created.flag,(construct_iff _).mpr ⟨first,rfl⟩,
      Runs.bind_iff.mpr ⟨out,t,continue_iff.mpr ⟨second,same⟩,.done⟩⟩

def program (p : FieldEval.Program) : Code p.decl.init (Trace p.decl.init) :=
  (driver p).bind fun out =>
    if p.driver.goal.accepts out then .done out else .blocked "unexpected field eval result"

def Execution (p : FieldEval.Program) (trace : Trace p.decl.init) (t : Bool) : Prop :=
  Flow.VM.Trace (expand p.setup p.decl.init) (Flow.VM.start (program p) false)
    (Flow.VM.start (.done trace) t)

theorem execution_iff :
    Execution p trace t ↔
      p.run = some trace ∧ Satisfied trace p.driver.goal ∧ trace.last.flag = t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,ran,checked⟩
    obtain ⟨run,post⟩ := driver_iff.mp ran
    split at checked
    · rename_i pass
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp checked
      exact ⟨run,accepts_iff.mp pass,post⟩
    · cases checked
  · rintro ⟨run,ok,same⟩
    refine ⟨trace,t,driver_iff.mpr ⟨run,same⟩,?_⟩
    rw [ite_eq_left (accepts_iff.mpr ok)]
    exact .done

theorem stages :
    Execution p trace t ↔
      ∃ created, Flow.VM.Trace (expand p.setup p.decl.init)
          (Flow.VM.start (construct p.decl) false) (Flow.VM.start (.done created) trace.before) ∧
        Flow.VM.Trace (expand p.setup p.decl.init)
          (Flow.VM.start (continueWith p created) trace.before) (Flow.VM.start (.done trace.last) t) ∧
        Satisfied trace p.driver.goal := by
  constructor
  · intro ok
    obtain ⟨run,passed,post⟩ := execution_iff.mp ok
    have steps := driver_iff.mpr ⟨run,post⟩
    rw [driver,Runs.bind_iff] at steps
    obtain ⟨created,_,first,rest⟩ := steps
    obtain ⟨_,rfl⟩ := (construct_iff _).mp first
    obtain ⟨out,v,last,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨created,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr last,passed⟩
  · rintro ⟨created,before,after,passed⟩
    have first := Flow.VM.execution_iff.mp before
    obtain ⟨_,same⟩ := (construct_iff _).mp first
    have steps : Runs (machine p.setup p.decl.init) (driver p) false trace t := by
      rw [driver,Runs.bind_iff]
      refine ⟨created,trace.before,first,Runs.bind_iff.mpr
        ⟨trace.last,t,Flow.VM.execution_iff.mp after,?_⟩⟩
      rw [same]
      exact .done
    obtain ⟨run,flag⟩ := driver_iff.mp steps
    exact execution_iff.mpr ⟨run,passed,flag⟩

def Success (p : FieldEval.Program) (strict : Bool) : Prop :=
  (strict = true → p.setup.argument = none) ∧ ∃ trace t, Execution p trace t

theorem success_iff {strict : Bool} :
    Success p strict ↔ p.success strict := by
  constructor
  · rintro ⟨allowed,trace,_,ran⟩
    obtain ⟨ok,passed,_⟩ := execution_iff.mp ran
    exact ⟨allowed,trace,ok,passed⟩
  · rintro ⟨allowed,trace,ok,passed⟩
    exact ⟨allowed,trace,trace.last.flag,execution_iff.mpr ⟨ok,passed,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith FieldEval.lexAll strict effective ts ∧ FieldEval.Parsed ts p ∧
    Success p strict

theorem pass_iff {strict effective} :
    Pass strict effective ↔ FieldEval.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.FieldFlow
