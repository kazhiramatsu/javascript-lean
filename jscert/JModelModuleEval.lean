import JModelModuleEvalClient
import JModelModuleNamespaceRead

/-!
One supplied Script, its decoded eval string and a single passive
module. The original profile assumes the host accepts the direct
eval. A separate guard theorem records the exact required permission
for the supplied caller and string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.EvalFile
open Test262 Test262.DynamicEval
open Flow (System Runs)
open Flow.Linear (machine)
open Modules (File)
open EvalFrame (Permission)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {root dep : File} {q : Trial} {permit : Permission}

def GraphRead (sys : System W Q R) (s : W) (strict : Bool) (root dep : File) (q : Trial) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicEval.parse root.source) s q.p s ∧
    Runs machine (EvalText.expression q.p.evalText) () q.path () ∧
    Modules.Parse.ascii q.path = some dep.name ∧
    NamespaceRead.Passive sys s root.name dep q.ns ∧
    Runs machine (ModuleLiveComposition.read ⟨dep.name,ModuleLive.namespaceKey⟩)
      q.ns.slots (.value (.space dep.name)) q.ns.slots ∧
    Runs machine (EvalClaims.compareAll q.ns q.p.claims) q.ns.slots q.answer q.ns.slots

theorem graph_iff : GraphRead sys s strict root dep q ↔ Graph strict root dep q := by
  rw [GraphRead,EvalText.caller_iff,EvalText.expression_iff,and_iff_left rfl,
    NamespaceRead.passive_iff,ModuleLiveComposition.read_iff,and_iff_left rfl,EvalClaims.compare_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.caller,h.source,h.request,h.loaded,h.object,h.assertions⟩⟩

def Evidence (sys : System W Q R) (s : W) (permit : Permission)
    (strict : Bool) (root dep : File) (q : Trial) :=
  GraphRead sys s strict root dep q ∧
    ∃ report, EvalClient.Client permit (outer strict root) q.p q.path q.ns
      (2+q.p.claims.length) report ∧ report.notices = [[.scalar .undef]]

theorem permission_iff :
    Evidence sys s permit strict root dep q ↔
    permit (outer strict root) q.p.evalText = true ∧ Completed strict root dep q := by
  constructor
  · rintro ⟨g,r,h,ok⟩
    have src := graph_iff.mp g
    have values := (EvalClient.notice h).2.2.2.mp ok
    obtain ⟨allowed,ran⟩ := (EvalClient.client_iff src.source).mp h
    obtain ⟨entered,checked,answer,seen,_,jobs⟩ := h
    have eq := Option.some.inj ((EvalClaims.compare_iff.mp seen).symm.trans (succeeds values))
    subst answer
    exact ⟨allowed,src,(EvalClient.entered_iff.mp entered).2,
      NativePromise.observed_iff.mp checked,values,r,ran,HandledThen.observed jobs⟩
  · rintro ⟨allowed,h⟩
    obtain ⟨r,ran,out⟩ := h.complete
    exact ⟨graph_iff.mpr h.files,r,(EvalClient.client_iff h.files.source).mpr
      ⟨allowed,ran⟩,out.done⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root dep q, files = [root,dep] ∧ Evidence sys s (fun _ _ => true) strict root dep q

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicEval.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,dep,q,eq,h⟩; exact ⟨root,dep,q,eq,permission_iff.mpr ⟨rfl,h⟩⟩
  · rintro ⟨root,dep,q,eq,h⟩; exact ⟨root,dep,q,eq,(permission_iff.mp h).2⟩

theorem wrong (g : GraphRead sys s strict root dep q)
    (allowed : permit (outer strict root) q.p.evalText = true) (bad : q.answer.passed = false) :
    ∃ r, EvalClient.Client permit (outer strict root) q.p q.path q.ns (2+q.answer.count) r ∧
      r.notices = [[.testError 0]] ∧ r.state.unhandled = [] := by
  have h := graph_iff.mp g
  obtain ⟨r,run,record⟩ := h.wrong bad
  exact ⟨r,(EvalClient.client_iff h.source).mpr ⟨allowed,run⟩,record⟩

end JsProof.JSCert.Registered.EvalFile
