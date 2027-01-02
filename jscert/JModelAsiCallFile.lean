import JModelAsiSplit
import JModelPipeline

/-!
Observe the same store on the source judgment and the unbounded
machine. File clients also execute the byte decoder and declaration
pass on the path to that store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
variable {r : Report} {strict : Bool} {src : String} {p : Script}

def Final (p : Script) (r : Report) (t : Memory) :=
  p.flatMap names = r.bindings.map Prod.fst ∧ t.calls.length = r.calls ∧
    ∀ kv ∈ r.bindings, Asi.Call.observed t kv = true

def Observed (p : Script) (r : Report) :=
  ∃ t, (∀ s, Evaluation p s (some (.primitive r.completion)) t) ∧ Final p r t

theorem observed : Agrees p r ↔ Observed p r := by
  constructor
  · rintro ⟨u,t,start,run,post⟩
    exact ⟨t,fun _ => starts.mpr ⟨u,start,trace_iff.mpr run⟩,post⟩
  · rintro ⟨t,run,post⟩
    obtain ⟨u,start,path⟩ := starts.mp (run {})
    exact ⟨u,t,start,trace_iff.mp path,post⟩

def Source (r : Report) (strict : Bool) (src : String) :=
  ∃ head body ts p, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    Asi.Scan.Scanned false (bytes body) ts ∧ Asi.Call.parse ts = some p ∧ Observed p r

theorem file : Asi.Call.Reported r strict src ↔ Source r strict src := by
  constructor
  · rintro ⟨head,body,ts,p,eq,h,scan,parsed,run⟩
    exact ⟨head,body,ts,p,eq,(headerOK_eq head).symm.trans h,scan,parsed,observed.mp run⟩
  · rintro ⟨head,body,ts,p,eq,h,scan,parsed,run⟩
    exact ⟨head,body,ts,p,eq,(headerOK_eq head).trans h,scan,parsed,observed.mpr run⟩

def Checked (r : Report) (strict : Bool) (src : String) :=
  ∃ head body p t, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    (∀ s, Flow.Runs machine (decode Asi.lexAll Asi.Call.parse body) s p s) ∧
    (∀ s, Flow.VM.Trace expand (Flow.VM.start
      ((decode Asi.lexAll Asi.Call.parse body).bind program) s)
      (Flow.VM.start (.done (some (.primitive r.completion))) t)) ∧ Final p r t

theorem checked {ts : Asi.Tokens} (read : LexedWith Asi.lexAll strict src ts)
    (parsed : Asi.Call.parse ts = some p) (expected : matchesReport p r = true) :
    Checked r strict src := by
  obtain ⟨head,body,eq,h,lex⟩ := read
  obtain ⟨t,run,post⟩ := observed.mp (agrees expected)
  have decoder : ∀ s, Flow.Runs machine (decode Asi.lexAll Asi.Call.parse body) s p s :=
    fun _ => decode_iff.mpr ⟨ts,lex,parsed,rfl⟩
  exact ⟨head,body,p,t,eq,(headerOK_eq head).symm.trans h,decoder,
    fun s => Flow.VM.execution_iff.mpr
      (Flow.Runs.bind_iff.mpr ⟨p,s,decoder s,Flow.VM.execution_iff.mp (run s)⟩),post⟩

end JsProof.JSCert.Registered.AsiCall
