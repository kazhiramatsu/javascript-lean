import JModelAsiCompose
import JModelPipeline

/-!
The report refers to the completion and exact global bindings of one
unbounded machine trace. A concrete file additionally checks the bytes
against the same decoder used before running the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

variable {r : Report} {strict : Bool} {src : String}

def Observed (strict : Bool) (r : Report) (p : Asi.Stmt) :=
  covers p r = true ∧
  (∀ x ∈ p.names, Asi.get x (Asi.initial p) = some .undef) ∧
  ∃ c t, Trace (compile p) (Asi.initial p) c t ∧ c.exit = .normal ∧ c.value = r.completion ∧
    scriptValue strict c.value = scriptValue strict r.completion ∧
    (∀ pair ∈ r.bindings, Asi.get pair.1 t = some pair.2) ∧
    Eventually p (Asi.initial p) c t

theorem observed : Agrees strict p r ↔ Observed strict r p := by
  constructor
  · rintro ⟨covers,c,t,run,normal,last,script,bindings⟩
    have path := complete.mp run
    exact ⟨covers,fun _ => hoisted,c,t,path,normal,last,script,bindings,stable path⟩
  · rintro ⟨covers,_,c,t,path,normal,last,script,bindings,_⟩
    exact ⟨covers,c,t,complete.mpr path,normal,last,script,bindings⟩

def Script (r : Report) (strict : Bool) (src : String) :=
  ∃ head body ts p, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    Scan.Scanned false (bytes body) ts ∧ Asi.parse ts = some p ∧ Observed strict r p

theorem file : Asi.Reported r strict src ↔ Script r strict src := by
  constructor
  · rintro ⟨head,body,ts,p,eq,h,scan,parsed,run⟩
    exact ⟨head,body,ts,p,eq,(headerOK_eq head).symm.trans h,scan,parsed,observed.mp run⟩
  · rintro ⟨head,body,ts,p,eq,h,scan,parsed,run⟩
    exact ⟨head,body,ts,p,eq,(headerOK_eq head).trans h,scan,parsed,observed.mpr run⟩

def load (p : Asi.Stmt) : Task Asi.Completion :=
  .write (Asi.initial p) (compile p)

def Checked (r : Report) (strict : Bool) (src : String) :=
  ∃ head body p c t, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    covers p r = true ∧
    (∀ s, Flow.Runs machine (decode Asi.lexAll Asi.parse body) s p s) ∧
    (∀ s, Trace ((decode Asi.lexAll Asi.parse body).bind load) s c t) ∧
    c.exit = .normal ∧ c.value = r.completion ∧
    scriptValue strict c.value = scriptValue strict r.completion ∧
    ∀ pair ∈ r.bindings, Asi.get pair.1 t = some pair.2

theorem checked {ts : Asi.Tokens} (read : LexedWith Asi.lexAll strict src ts)
    (parsed : Asi.parse ts = some p) (expected : matchesReport r p = true) :
    Checked r strict src := by
  obtain ⟨head,body,eq,h,lex⟩ := read
  obtain ⟨covers,c,t,run,normal,last,script,bindings⟩ := agrees expected strict
  have decoder : ∀ s, Flow.Runs machine (decode Asi.lexAll Asi.parse body) s p s :=
    fun _ => decode_iff.mpr ⟨ts,lex,parsed,rfl⟩
  exact ⟨head,body,p,c,t,eq,(headerOK_eq head).symm.trans h,covers,decoder,
    fun s => Flow.VM.execution_iff.mpr
      (Flow.Runs.bind_iff.mpr ⟨p,s,decoder s,.write (runs run)⟩),
    normal,last,script,bindings⟩

end JsProof.JSCert.Registered.AsiMachine
