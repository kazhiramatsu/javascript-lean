import JModelSyncParamReport
import JModelProgramLink

/-!
Bind the outer bytes to the VM path that parses the inner eval
declaration. All allowed initial stores are quantified, including any
existing global arguments property for arrows. The continuation gets
the exact final activation and either a catch or a successful receipt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ParamEval
open Test262 Test262.SyncEvalParams
open Test262.AsyncEvalParams.Inner (Declaration)
open Flow (Runs)
open Flow.Linear (Code machine require require_iff fetch)
variable {s t u : SyncEvalParams.Store} {target : Target} {d : Declaration} {g : Global}
  {a : SyncEvalParams.Arrow} {b : SyncEvalParams.Block} {p : SyncEvalParams.Program}
  {e : Entry} {r : Receipt}

variable {v : Answer} {ts : SyncEvalParams.Tokens} {input src : String} {strict : Bool}

abbrev actual := ReadProgram.actual SyncEvalParams.lexAll SyncEvalParams.parse program

theorem actual_iff (read : SyncEvalParams.lexAll input = .ok ts)
    (parsed : SyncEvalParams.parse ts = some p) :
    ReadProgram.Trace (actual input) s (p,v) t ↔ Runs machine (program p) s v t :=
  (ReadProgram.actual_of_parse read parsed).trans Flow.VM.execution_iff

def Verified (input : String) (p : SyncEvalParams.Program) : Prop :=
  ReadProgram.Total SyncEvalParams.lexAll SyncEvalParams.parse program input p
    (fun s => p.target.before s.global = true)
    (fun s _ t => t.global = s.global)

theorem verified (read : SyncEvalParams.lexAll input = .ok ts)
    (parsed : SyncEvalParams.parse ts = some p) :
    p.Succeeds ↔ Verified input p := by
  constructor
  · intro ok
    refine ⟨⟨{global := none},initial p.target⟩,?_⟩
    intro start pre
    obtain ⟨answer,final,ran⟩ := (observed (s := start)).mp (ok start.global pre)
    exact ⟨_,_,(actual_iff read parsed).mpr ran,unchanged_global ran⟩
  · intro all g pre
    obtain ⟨answer,final,trace,_⟩ := all.all {global := g} pre
    exact (observed (s := {global := g})).mpr ⟨_,_,(actual_iff read parsed).mp trace⟩

def Source (strict : Bool) (src : String) :=
  strict = false ∧ ∃ head input ts p,
    src = script strict (head ++ input) ∧ headerOK head = true ∧
    SyncEvalParams.lexAll input = .ok ts ∧ SyncEvalParams.parse ts = some p ∧
    Verified input p ∧ p.Evidence

theorem file : SyncEvalParams.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ordinary,_,_,⟨head,body,eq,comment,read⟩,parsed,ok⟩
    exact ⟨ordinary,head,body,_,_,eq,comment,read,parsed,
      (verified read parsed).mp ok,SyncEvalParams.Program.evidence ok⟩
  · rintro ⟨ordinary,head,body,_,_,eq,comment,read,parsed,ok,_⟩
    exact ⟨ordinary,_,_,⟨head,body,eq,comment,read⟩,parsed,(verified read parsed).mpr ok⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion SyncEvalParams.Store Q R} {z : A}
    {next : SyncEvalParams.Program → Answer → Flow.Plan SyncEvalParams.Store Q R A}
    (read : SyncEvalParams.lexAll input = .ok ts) (parsed : SyncEvalParams.parse ts = some p)
    (trace : ReadProgram.Trace (actual input) s (p,v) t) :
    Flow.VM.Trace exp (Flow.VM.start
      (ReadProgram.resume SyncEvalParams.lexAll SyncEvalParams.parse program input next) s)
      (Flow.VM.start (.done z) u) ↔
    Flow.VM.Trace exp (Flow.VM.start (next p v) t) (Flow.VM.start (.done z) u) :=
  ReadProgram.continue_iff read parsed (Flow.VM.execution_iff.mpr ((actual_iff read parsed).mp trace))

end JsProof.JSCert.Registered.ParamEval
