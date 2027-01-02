import JModelPowerTableLoops
import JModelScannedFile

/-!
The relational scanner and the bounded concrete scanner both feed
the same VM. The fixed input file binds its header, body, program and
final store. The counter traversal can resume in an effectful caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PowerTable
open Test262 Test262.OperatorTable
open Values (Number)
open Flow.Linear (machine Code fetch require require_iff)
variable {s t : Store} {c d : Counters} {a : Setup} {q : Trial}
  {ls : List OperatorTable.Loop} {p : OperatorTable.Program} {strict : Bool} {src : String}

def program (p : OperatorTable.Program) : Code Store Unit :=
  (Flow.Series.compile prepare p.initial).bind fun _ => nest p.trial p.loops []

theorem executed :
    ReadProgram.Trace (program p) [] () s ↔
      Initialized p.initial [] s ∧ OperatorTable.Runs s p.trial p.loops [] := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,body⟩
    obtain ⟨good,rfl⟩ := nest_iff.mp body
    exact ⟨initialized.mp init,good⟩
  · rintro ⟨init,good⟩
    exact ⟨(),s,initialized.mpr init,nest_iff.mpr ⟨good,rfl⟩⟩

def Source (strict : Bool) (src : String) :=
  ScannedFile.Source BinaryScript.Lex.read OperatorTable.parse program []
    (fun _ _ _ => True) strict src

theorem file : OperatorTable.Pass strict src ↔ Source strict src := by
  rw [Source,ScannedFile.file_iff]
  constructor
  · rintro ⟨h,b,ts,p,eq,comment,scan,parse,s,init,body⟩
    exact ⟨h,b,ts,p,eq,comment,scan,parse,(),s,executed.mpr ⟨init,body⟩,trivial⟩
  · rintro ⟨h,b,ts,p,eq,comment,scan,parse,⟨⟩,s,trace,_⟩
    exact ⟨h,b,ts,p,eq,comment,scan,parse,s,executed.mp trace⟩

variable {input head : String} {ts : OperatorTable.Tokens}

def Concrete (strict : Bool) (src : String) :=
  ReadProgram.File OperatorTable.lexAll OperatorTable.parse program []
    (fun _ _ _ => True) strict src

theorem concrete (bind : src = head ++ input) (valid : headerOK head = true)
    (read : OperatorTable.lexAll input = .ok ts) (parsed : OperatorTable.parse ts = some p)
    (pass : OperatorTable.check p = true) (strict : Bool) :
    Concrete strict (script strict src) := by
  obtain ⟨s,ran⟩ := checked.mp pass
  exact ReadProgram.file_iff.mpr ⟨ts,p,lexedWith _ bind valid read strict,parsed,
    (),s,executed.mpr ran,trivial⟩

theorem replay (certificate : Concrete strict src) : OperatorTable.Pass strict src := by
  obtain ⟨tokens,p,⟨head,input,eq,comment,read⟩,parsed,⟨⟩,u,trace,_⟩ :=
    ReadProgram.file_iff.mp certificate
  exact ⟨head,input,tokens,p,eq,comment,BinaryScript.lexed read,parsed,u,executed.mp trace⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion Store Q R}
    {next : OperatorTable.Program → Unit → Flow.Plan Store Q R A} {v : A}
    (read : OperatorTable.lexAll input = .ok ts) (parsed : OperatorTable.parse ts = some p)
    (init : Initialized p.initial [] s) (all : OperatorTable.Runs s p.trial p.loops []) :
    Flow.VM.Trace exp
        (Flow.VM.start (ReadProgram.resume OperatorTable.lexAll OperatorTable.parse program input next) [])
        (Flow.VM.start (.done v) t) ↔
    Flow.VM.Trace exp (Flow.VM.start (next p ()) s) (Flow.VM.start (.done v) t) :=
  ReadProgram.continue_iff read parsed (executed.mpr ⟨init,all⟩)

end JsProof.JSCert.Registered.PowerTable
