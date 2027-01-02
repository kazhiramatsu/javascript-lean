import JModelMemberFrame
import JModelReadProgram

/-!
Replay the decoder, the assignment and the independent read-back as
one trace. The continuation receives the parsed program and its value in
the same heap, so any subsequent mutation starts after the assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MemberWrite
open Test262 Test262.MemberIdentifier
open GeneratorMeta (V)
open Values (Text)
open ObjectBox (World)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff lift atomic require require_iff)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
variable {Q R : Type} {sys : System World Q R} {h t : World}
  {fire : Dispatcher ObjectBox.State Q R} {f : MemberIdentifier.Frame}
  {strict : Bool} {id : Objects.ObjectId} {key : Text} {query : Option Query}

variable {src body : String} {p : MemberIdentifier.Program}

def program (strict : Bool) (p : MemberIdentifier.Program) : Flow.Linear.Code World V :=
  .write p.frame.heap (statement invoke strict p.frame)

theorem executed {v : V} :
    ReadProgram.Trace (program strict p) h v t ↔ Passed strict p t ∧ v = p.frame.rhs := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,Runs.write_iff]
  exact statement_iff invoked

def Source (strict : Bool) (src : String) :=
  ReadProgram.File lexAll parse (program strict) ObjectBox.initial
    (fun q v _ => v = q.frame.rhs) strict src

theorem file : MemberIdentifier.Pass strict src ↔ Source strict src := by
  rw [Source,ReadProgram.file_iff]
  constructor
  · rintro ⟨head,input,ts,p,t,same,h,lex,_,parsed,ok⟩
    exact ⟨ts,p,⟨head,input,same,h,lex⟩,parsed,_,t,executed.mpr ⟨ok,rfl⟩,rfl⟩
  · rintro ⟨ts,p,⟨head,input,same,h,lex⟩,parsed,_,t,ran,_⟩
    exact ⟨head,input,ts,p,t,same,h,lex,MemberIdentifier.lexed lex,parsed,(executed.mp ran).1⟩

theorem resume {ts : MemberIdentifier.Tokens} {A : Type} {a : A} {u : World}
    {exp : Flow.Expansion World Q R} {k : MemberIdentifier.Program → V → Plan World Q R A}
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p) (ran : Passed strict p t) :
    Flow.VM.Trace exp (Flow.VM.start (ReadProgram.resume lexAll parse (program strict) body k) h)
        (Flow.VM.start (.done a) u) ↔
      Flow.VM.Trace exp (Flow.VM.start (k p p.frame.rhs) t) (Flow.VM.start (.done a) u) :=
  ReadProgram.continue_iff lex parsed (executed.mpr ⟨ran,rfl⟩)

end JsProof.JSCert.Registered.MemberWrite
