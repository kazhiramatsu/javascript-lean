import FlowGeneratorMethodDriver

/-!
The entire effective source must parse. Validation and mode precede the
first command. After execution we require a request and an assertion.
The bounded producer is sufficient but finite executions need no fixed limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Report Event SafeRun Ran)
open Flow.VM (start)

def run (strict : Bool) (p : GeneratorMethod.Program) : Task (List Event) :=
  insist p.valid <| insist (p.modeOK strict) <|
    (driver p.commands).bind fun log =>
      insist (log.any Event.request) <|
      insist (log.any fun e => !e.request) (.done log)

def Trace (strict : Bool) (p : GeneratorMethod.Program) (r : Report) : Prop :=
  Flow.VM.Trace expansion (start (run strict p) {strict}) (start (.done r.events) r.memory)

def Success (strict : Bool) (p : GeneratorMethod.Program) : Prop := ∃ r, Trace strict p r

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith GeneratorMethod.lexAll strict effective ts ∧
    GeneratorMethod.parse ts = some p ∧ Success strict p

variable {strict : Bool} {effective : String} {p : GeneratorMethod.Program} {r : Report}

theorem trace_iff : Trace strict p r ↔
    p.valid = true ∧ p.modeOK strict = true ∧ Ran {strict} p.commands r ∧ r.observed = true := by
  obtain ⟨h,es⟩ := r
  rw [Trace,Flow.VM.execution_iff,run,insist_iff,insist_iff,Runs.bind_iff]
  constructor
  · rintro ⟨valid,mode,_,_,body,rest⟩
    obtain ⟨requested,rest⟩ := insist_iff.mp rest
    obtain ⟨tested,last⟩ := insist_iff.mp rest
    cases last
    refine ⟨valid,mode,driver_iff.mp body,?_⟩
    rw [Report.observed,Bool.and_eq_true]; exact ⟨requested,tested⟩
  · rintro ⟨valid,mode,body,seen⟩
    rw [Report.observed,Bool.and_eq_true] at seen
    obtain ⟨requested,tested⟩ := seen
    exact ⟨valid,mode,_,_,driver_iff.mpr body,insist_iff.mpr ⟨requested,
      insist_iff.mpr ⟨tested,.done⟩⟩⟩

theorem Trace.effects (ran : Trace strict p r) :
    ∃ parts, Flow.VM.Trace expansion (start (compile p.commands) {strict})
        (start (.done parts) r.memory) ∧ parts.length = p.commands.length ∧
      r.events = parts.flatten ∧ SafeRun {strict} p.commands r ∧
      r.memory.Clean ∧ r.observed = true := by
  obtain ⟨_,_,steps,observed⟩ := trace_iff.mp ran
  obtain ⟨parts,all,eq⟩ := segment steps
  obtain ⟨safe,clean⟩ := steps.safe (by intro x bad; cases bad)
  exact ⟨parts,Flow.VM.execution_iff.mpr all,chunk_count all,eq,safe,clean,observed⟩

theorem success_iff : Success strict p ↔ p.valid = true ∧ GeneratorMethod.Success strict p := by
  constructor
  · rintro ⟨r,run⟩
    obtain ⟨valid,mode,did,seen⟩ := trace_iff.mp run
    exact ⟨valid,mode,r,did,seen⟩
  · rintro ⟨valid,mode,r,did,seen⟩
    exact ⟨r,trace_iff.mpr ⟨valid,mode,did,seen⟩⟩

theorem pass_iff : Pass strict effective ↔ GeneratorMethod.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,ok⟩; exact ⟨ts,p,lex,read,success_iff.mp ok⟩
  · rintro ⟨ts,p,lex,read,ok⟩; exact ⟨ts,p,lex,read,success_iff.mpr ok⟩

theorem checked {required : GeneratorMethod.Modes} (ok : GeneratorMethod.check required p = true)
    (mode : Bool) (included : required.includes mode = true) : Success mode p :=
  success_iff.mpr ⟨(GeneratorMethod.selected ok mode included).1,GeneratorMethod.success ok mode included⟩

theorem pass {src header body : String} {ts : GeneratorMethod.Tokens}
    {required : GeneratorMethod.Modes} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : GeneratorMethod.lexAll body = .ok ts) (read : GeneratorMethod.parse ts = some p)
    (ok : GeneratorMethod.check required p = true) (mode : Bool) (included : required.includes mode = true) :
    Pass mode (script mode src) :=
  ⟨ts,p,lexedWith GeneratorMethod.lexAll bind comment tokens mode,read,checked ok mode included⟩

theorem Pass.effects (accepted : Pass strict effective) :
    ∃ ts p r, LexedWith GeneratorMethod.lexAll strict effective ts ∧
      GeneratorMethod.parse ts = some p ∧ Trace strict p r ∧
      SafeRun {strict} p.commands r ∧ r.memory.Clean ∧ r.observed = true := by
  obtain ⟨ts,p,lex,parsed,r,run⟩ := accepted
  obtain ⟨_,_,_,_,safe,clean,seen⟩ := run.effects
  exact ⟨ts,p,r,lex,parsed,run,safe,clean,seen⟩

end JsProof.Test262.GeneratorMethodComposition
