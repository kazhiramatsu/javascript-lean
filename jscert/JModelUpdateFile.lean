import JModelUpdateSeries
import JModelReadProgram

/-!
The source proof covers all update commands. When a callback follows
the script, execution resumes in the final heap, with the same parsed
program supplied to the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Postfix
open Test262 Test262.Update
open GeneratorMeta (V)
open ObjectBox (World State)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
open Objects.Update (Operation)

variable {Q R : Type} {sys : System World Q R}
  {h t : World} {v : V}

variable {p : Update.Program} {strict : Bool} {src : String}

def program (p : Update.Program) : Flow.Linear.Code World Unit := scriptCode p.commands

def post (p : Update.Program) (_ : Unit) (_ : World) : Prop :=
  p.commands.any Command.observes = true ∧ p.commands.any Command.updates = true

def Source (strict : Bool) (src : String) :=
  ReadProgram.File lexAll parse program Update.initial post strict src

theorem path :
    ReadProgram.Trace (program p) Update.initial () t ↔ Executed (Update.start p.commands) p.commands t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,scriptCode,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,entry,body⟩
    obtain rfl := declared.mp entry
    exact executed.mp body
  · intro ok
    exact ⟨(),_,declared.mpr rfl,executed.mpr ok⟩

theorem file : Update.Pass strict src ↔ Source strict src := by
  rw [Source,ReadProgram.file_iff]
  constructor
  · rintro ⟨ts,p,t,read,parsed,seen,used,ok⟩
    exact ⟨ts,p,read,parsed,(),t,path.mpr ok,seen,used⟩
  · rintro ⟨ts,p,read,parsed,⟨⟩,t,run,seen,used⟩
    exact ⟨ts,p,t,read,parsed,seen,used,path.mp run⟩

theorem continue_after {body : String} {ts : Tokens} {A : Type} {a : A}
    {exp : Flow.Expansion World Q R} {k : Update.Program → Unit → Plan World Q R A}
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p) (pass : Passed p h) :
    Flow.VM.Trace exp (Flow.VM.start (ReadProgram.resume lexAll parse program body k) Update.initial)
        (Flow.VM.start (.done a) t) ↔
      Flow.VM.Trace exp (Flow.VM.start (k p ()) h) (Flow.VM.start (.done a) t) :=
  ReadProgram.continue_iff lex parsed (path.mpr pass.2.2)

end JsProof.JSCert.Registered.Postfix
