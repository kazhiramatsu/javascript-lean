import JModelDescriptorPersistence
import JModelDescriptorRegions
import JModelReadProgram
import FlowClassLinearClosed

/-!
All declarations are established once, including those inside handlers.
Only the statement pass may be split. Bind the same reader and exact
program to both files, and expose the final store to an open caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DescriptorControl
open Test262 Test262.Descriptors
open DescriptorScripts (V Store Action Statement)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper range : Bool}
  {a : DescriptorScripts.Action} {actions prior tail : List DescriptorScripts.Action}
  {src : String}

open Flow.Linear (closed closed_iff)
open DescriptorScripts (fresh)
variable {B : Type} {xs : List B} {setupBlock : Store → B → Store}
  {runBody : List B → Code Unit} {parser : Lex.Tokens → Option (List B)}
  {safe observed : List B → Bool}

def program (setupBlock : Store → B → Store) (runBody : List B → Code Unit)
    (xs : List B) : Flow.Linear.Code Store Unit :=
  closed (follow (process setupBlock xs) (runBody xs))

theorem program_iff :
    ReadProgram.Trace (program setupBlock runBody xs) fresh () t ↔
      Runs isolated (runBody xs) (xs.foldl setupBlock fresh) () t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,closed_iff (sys := isolated),follow_iff]
  constructor
  · rintro ⟨_,start,rest⟩
    cases process_iff.mp start
    exact rest
  · exact fun ran => ⟨_,process_iff.mpr rfl,ran⟩

def Script (parser : Lex.Tokens → Option (List B)) (setupBlock : Store → B → Store)
    (runBody : List B → Code Unit) (safe observed : List B → Bool)
    (strict : Bool) (src : String) :=
  ReadProgram.File SearchScripts.lexAll parser (program setupBlock runBody) fresh
    (fun xs _ _ => safe xs = true ∧ observed xs = true) strict src

theorem script_iff :
    Script parser setupBlock runBody safe observed strict src ↔
      ∃ tokens xs, LexedWith SearchScripts.lexAll strict src tokens ∧ parser tokens = some xs ∧
        safe xs = true ∧ observed xs = true ∧
        ∃ t, Runs isolated (runBody xs) (xs.foldl setupBlock fresh) () t := by
  rw [Script,ReadProgram.file_iff]
  constructor
  · rintro ⟨_,_,read,parsed,⟨⟩,_,ran,scope,check⟩
    exact ⟨_,_,read,parsed,scope,check,_,program_iff.mp ran⟩
  · rintro ⟨_,_,read,parsed,scope,check,_,ran⟩
    exact ⟨_,_,read,parsed,(),_,program_iff.mpr ran,scope,check⟩

def Recovery (helper strict : Bool) :=
  Script DescriptorRecovery.parse DescriptorRecovery.setup (blocks strict helper)
    DescriptorRecovery.safe DescriptorRecovery.obligation strict

theorem recovery_file :
    DescriptorRecovery.Pass helper strict src ↔ Recovery helper strict src := by
  rw [Recovery,script_iff]
  constructor
  · rintro ⟨_,_,read,parsed,safe,observed,_,ran⟩
    exact ⟨_,_,read,parsed,safe,observed,_,blocks_iff.mpr ran⟩
  · rintro ⟨_,_,read,parsed,safe,observed,_,ran⟩
    exact ⟨_,_,read,parsed,safe,observed,_,blocks_iff.mp ran⟩

def Control (helper strict : Bool) :=
  Script DescriptorFlow.parse DescriptorFlow.setup (regions strict helper)
    DescriptorFlow.safe DescriptorFlow.obligation strict

theorem control_file :
    DescriptorFlow.Pass helper strict src ↔ Control helper strict src := by
  rw [Control,script_iff]
  constructor
  · rintro ⟨_,_,read,parsed,safe,observed,_,ran⟩
    exact ⟨_,_,read,parsed,safe,observed,_,regions_iff.mpr ran⟩
  · rintro ⟨_,_,read,parsed,safe,observed,_,ran⟩
    exact ⟨_,_,read,parsed,safe,observed,_,regions_iff.mp ran⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion Store Q R} {answer : A}
    {next : List B → Unit → Flow.Plan Store Q R A} {input : String} {ts : Lex.Tokens}
    (read : SearchScripts.lexAll input = .ok ts) (parsed : parser ts = some xs)
    (ran : Runs isolated (runBody xs) (xs.foldl setupBlock fresh) () t) :
    Flow.VM.Trace exp (Flow.VM.start
      (ReadProgram.resume SearchScripts.lexAll parser (program setupBlock runBody) input next) fresh)
      (Flow.VM.start (.done answer) u) ↔
    Flow.VM.Trace exp (Flow.VM.start (next xs ()) t) (Flow.VM.start (.done answer) u) :=
  ReadProgram.continue_iff read parsed (program_iff.mpr ran)

end JsProof.JSCert.Registered.DescriptorControl
