import JModelHtmlCreate
import FlowClassEvents
import JModelBoundProgram

/-!
Check every method lookup and argument binding at the source assertion.
An assertion can expect an abrupt completion. The caller receives each
conversion trace in order, including the operations that threw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.HtmlCall
open Test262 Test262.AnnexHtml
open Values (Text)
open Flow (Plan Runs)
open Flow.Linear (Code machine fetch fetching insist insisting require require_iff)
variable {W Q R : Type} {sys : Flow.System W Q R} {s t u : W}
  {m : Method} {r v : AnnexHtml.Input} {x y : Text} {e : AnnexHtml.Fault}
  {z : ResultTrace} {name : String} {a : Assertion} {d : AnnexHtml.Decl}
  {xs : List Assertion} {log : List ResultTrace}

def checkOne (d : AnnexHtml.Decl) (a : Assertion) : Code W ResultTrace :=
  fetch (method a.name) fun m =>
  fetch (a.source.receiver d) fun r =>
  fetch (a.arg.resolve d) fun v =>
    (invoke coerce m r v).bind fun z => require (z.result = a.expected) (.done z)

theorem checked : Runs machine (checkOne d a) s z t ↔
    Observed d a z ∧ z.result = a.expected ∧ s = t := by
  rw [checkOne,fetching]
  constructor
  · rintro ⟨m,found,rest⟩
    obtain ⟨r,this,rest⟩ := fetching.mp rest
    obtain ⟨v,arg,rest⟩ := fetching.mp rest
    obtain ⟨_,_,run,endOfCall⟩ := Runs.bind_iff.mp rest
    obtain ⟨ok,rfl⟩ := created.mp run
    obtain ⟨same,done⟩ := require_iff.mp endOfCall
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨⟨m,r,v,found,this,arg,ok⟩,same,rfl⟩
  · rintro ⟨⟨m,r,v,found,this,arg,ok⟩,same,rfl⟩
    exact ⟨m,found,fetching.mpr ⟨r,this,fetching.mpr ⟨v,arg,Runs.bind_iff.mpr
      ⟨z,s,created.mpr ⟨ok,rfl⟩,require_iff.mpr ⟨same,.done⟩⟩⟩⟩⟩

theorem series :
    Runs machine (Flow.Events.compile (checkOne d) xs) s log t ↔
      Completed d xs log ∧ s = t := by
  constructor
  · intro run
    induction xs generalizing log with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp run
      exact ⟨.done,rfl⟩
    | cons a xs ih =>
      obtain ⟨_,_,_,one,rest,rfl⟩ := Flow.Events.cons.mp run
      obtain ⟨observed,correct,rfl⟩ := checked.mp one
      obtain ⟨later,rfl⟩ := ih rest
      exact ⟨.step observed correct later,rfl⟩
  · rintro ⟨ok,rfl⟩
    induction ok with
    | done => exact .done
    | step observed correct _ ih =>
      exact Flow.Events.cons.mpr ⟨_,_,_,checked.mpr ⟨observed,correct,rfl⟩,ih,rfl⟩

def code (p : AnnexHtml.Program) : Code W (List ResultTrace) :=
  Flow.Events.compile (checkOne p.decl) p.assertions

def Source (strict : Bool) (src : String) :=
  ∃ h input p, src = script strict (h ++ input) ∧ headerOK h = true ∧
    p.assertions ≠ [] ∧ ∀ W : Type, ∀ s : W,
      ReadProgram.Total AnnexHtml.lexAll AnnexHtml.parse code input p (fun w => w = s)
        (fun w result t => Completed p.decl p.assertions result ∧ w = t)

theorem file {strict : Bool} {src : String} : AnnexHtml.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,p,⟨h,input,same,valid,read⟩,parsed,many,events,run⟩
    refine ⟨h,input,p,same,valid,many,fun W s => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact ⟨events,_,(ReadProgram.actual_of_parse read parsed).mpr
      (Flow.VM.execution_iff.mpr (series.mpr ⟨run,rfl⟩)),run,rfl⟩
  · rintro ⟨h,input,p,same,valid,many,cert⟩
    obtain ⟨events,_,run,completed,_⟩ := (cert Unit ()).all _ rfl
    obtain ⟨⟨ts,read,parsed⟩,_⟩ := ReadProgram.actual_iff.mp run
    exact ⟨ts,p,⟨h,input,same,valid,read⟩,parsed,many,events,completed⟩

end JsProof.JSCert.Registered.HtmlCall
