import FlowJumpLineRun

/-!
The four source sites share their var counters and the cumulative
read count. The zero final read count follows from the VM trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLineComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLine (Job Site readIndex writeIndex current agrees sample)
variable {s t : World} {again nl : Bool} {site : Site} {j : Job} {js ks : List Job}
    {x : Block World V} {a : JumpLine.Action} {p : JumpLine.Program}

open JumpLine (lex parse check)

def series (again : Bool) (jobs : List Job) := Flow.Series.compile (row again) jobs

theorem series_eq (again jobs s) : store (series again jobs) s = JumpLine.series again jobs s := by
  induction jobs generalizing s with
  | nil => rfl
  | cons j js ih =>
    change store ((row again j).bind fun _ => series again js) s = _
    rw [store_then,row_eq,JumpLine.series]
    exact continue_eq ih

theorem series_iff : Trace (series again js) s () t ↔ JumpLine.History again js s t := by
  rw [Trace,store_trace,series_eq,JumpLine.series_iff]

theorem append : Trace (series again (js ++ ks)) s () t ↔
    ∃ u, Trace (series again js) s () u ∧ Trace (series again ks) u () t :=
  Flow.Series.trace_append

theorem no_reads (path : Trace (series again js) s () t) : t.reads = s.reads :=
  (series_iff.mp path).no_reads

def Observed (p : JumpLine.Program) :=
  p.jobs.length = 4 ∧ ∃ t, Trace (series p.again p.jobs) {} () t

theorem observed_iff : Observed p ↔ JumpLine.Observed p := by
  constructor
  · rintro ⟨len,t,path⟩
    exact ⟨len,t,series_iff.mp path,no_reads path⟩
  · rintro ⟨len,t,hist,_⟩; exact ⟨len,t,series_iff.mpr hist⟩

theorem check_iff : check p = true ↔ Observed p :=
  JumpLine.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpLine.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  JumpLine.replay (pass_iff.mp ok)

end JsProof.Test262.JumpLineComposition
