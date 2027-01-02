import JModelStmtEvalProbe
import JModelBoundProgram

/-!
Run the entire outer Script with the actual initializer and all the
observations. The result belongs to the caller. Its value need not
coincide with the value produced by eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairEval
open Test262 Test262.StatementPairEval
open GeneratorMeta (V num key str unpack repack)
open StatementPair (Frame Place)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPairEval.Program}
  {v : V} {strict : Bool} {src input : String} {text : Values.Text}
  {extra : Option Nat} {out : StatementPairEval.Outcome}

def program (strict : Bool) (p : StatementPairEval.Program) :
    Code StatementPair.Frame StatementPairEval.Outcome :=
  (install strict p.expected).bind fun _ =>
  (direct strict p.code).bind fun v =>
  (restore p.expected v).bind fun _ =>
  (Flow.Events.compile compare p.probes).bind fun log =>
    .read fun h => .done ⟨h,log,StatementPair.observe (finish strict p.probes)⟩

theorem trace_iff : ReadProgram.Trace (program strict p) start out t ↔
    StatementPairEval.Finished strict p out ∧ out.caller = t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,init,rest⟩
    obtain ⟨v,u,body,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨⟨⟩,h,write,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨log,w,checks,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨proof,rfl⟩ := checked.mp checks
    rw [Runs.read_iff,Runs.done_iff] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨⟨rfl,s,v,u,installed.mp init,called.mp body,restored.mp write,proof⟩,rfl⟩
  · obtain ⟨h,log,result⟩ := out
    rintro ⟨⟨eq,s,v,u,init,body,write,proof⟩,rfl⟩
    change result = _ at eq
    cases eq
    exact ⟨(),s,installed.mpr init,Runs.bind_iff.mpr ⟨v,u,called.mpr body,Runs.bind_iff.mpr
      ⟨(),h,restored.mpr write,Runs.bind_iff.mpr ⟨log,h,checked.mpr ⟨proof,rfl⟩,.read .done⟩⟩⟩⟩

def Certificate (strict : Bool) (input : String) (p : StatementPairEval.Program) :=
  ReadProgram.Total StatementPairEval.lex StatementPairEval.parse (program strict) input p
    (fun h => h = start) (fun _ result final =>
      StatementPairEval.Finished strict p result ∧ result.caller = final)

def Source (caller : Bool) (src : String) :=
  ∃ h input p, src = script caller (h ++ input) ∧ headerOK h = true ∧
    ∀ strict, Certificate strict input p

theorem file : StatementPairEval.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,p,⟨h,input,same,valid,tokens⟩,parsed,both⟩
    refine ⟨h,input,p,same,valid,fun caller => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    obtain ⟨result,ok⟩ := both caller
    exact ⟨result,result.caller,(ReadProgram.actual_of_parse tokens parsed).mpr
      (trace_iff.mpr ⟨ok,rfl⟩),ok,rfl⟩
  · rintro ⟨h,input,p,same,valid,both⟩
    obtain ⟨ts,tokens,parsed⟩ := (both strict).parsed
    refine ⟨ts,p,⟨h,input,same,valid,tokens⟩,parsed,?_⟩
    intro caller
    obtain ⟨result,_,_,ok,_⟩ := (both caller).all _ rfl
    exact ⟨result,ok⟩

theorem visible (ok : ReadProgram.Trace (program strict p) start out t) :
    t.env.locals = [] ∧ ∃ s v inner, Runs machine (direct strict p.code) s v inner ∧
      t.heap = inner.heap ∧ t.closure = inner.closure ∧
      t.env.target.own (key "result") = some (.data v true true false) ∧
      ∀ permission, EvalResult.perform engine permission (site strict)
        (.primitive (.text p.code)) s = some (.normal v,inner) ↔ permission = true := by
  obtain ⟨⟨_,s,v,inner,_,run,write,_⟩,rfl⟩ := trace_iff.mp ok
  obtain ⟨locals,heap,clo,result,_⟩ := committed write
  exact ⟨locals,s,v,inner,called.mpr run,heap,clo,result,run.perform_iff⟩

end JsProof.JSCert.Registered.PairEval
