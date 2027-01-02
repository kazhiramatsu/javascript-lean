import JModelModuleJSONRun
import JModelModuleJSONQueue
import Test262ModuleJSON

/-!
Reconstruct the actual JSON module receipt, including the possibility
that a complete control reports false. Dynamic import must reuse the
statically allocated value. All prerequisites and the final assertion
thread one world, even in the presence of destructive property probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONFile
open Test262 Test262.ModuleJSON
open Flow (System)
open Flow.Linear (machine)
open ModuleJSONRun (statements statements_iff observation_iff)
open ModuleJSONQueue (activate report)

variable {Q R : Type} {sys : System World Q R} {s : World} {f : ModuleJSON.Handler}
  {g : ModuleJSON.Graph} {r : ModuleJSON.Result}

def Asynchronous (sys : System World Q R) (g : ModuleJSON.Graph) (f : ModuleJSON.Handler)
    (s : World) (r : ModuleJSON.Result) :=
  ∃ t v q out, Flow.Runs sys (statements ⟨g,g.root,none⟩ g.root.steps) s () t ∧
    ModuleNamespace.has g.db f.target (.name "then") = some false ∧
    g.value f.target = some v ∧ Flow.Runs machine activate {} () q ∧
    Flow.Runs sys (ModuleJSONRun.observe ⟨g,g.root,some f⟩ f.body) t r.passed r.after ∧
    Flow.Runs machine (report r.passed) q out.notice out.state ∧ r.receipt = some out

theorem delivered_iff : Asynchronous sys g f s r ↔ Delivered g f s r := by
  constructor
  · rintro ⟨t,v,q,out,prior,noThen,load,start,finish,sent,receipt⟩
    have ok : ModuleJSONQueue.Sent r.passed out := ⟨q,start,sent⟩
    exact ⟨noThen,⟨v,load,(cache_hit load).2⟩,
      ⟨t,statements_iff.mp prior,observation_iff.mp finish⟩,
      ⟨out,receipt,ModuleJSONQueue.sent_iff.mp ok,ModuleJSONQueue.all_settled ok⟩⟩
  · intro h
    obtain ⟨v,load,_⟩ := h.reused
    obtain ⟨t,prior,finish⟩ := h.assertion
    obtain ⟨out,receipt,done,_⟩ := h.notified
    obtain ⟨q,start,sent⟩ := ModuleJSONQueue.sent_iff.mpr done
    exact ⟨t,v,q,out,statements_iff.mpr prior,h.noThen,load,start,observation_iff.mpr finish,
      sent,receipt⟩

theorem same_import (h : Asynchronous sys g f s r) :
    ∃ v, cached f.target g.loaded.cache = some v ∧
      ∀ after, follow g after (.space f.target) [GeneratorMeta.key "default"] = some (.data v) := by
  obtain ⟨v,load,cache⟩ := (delivered_iff.mp h).reused
  exact ⟨v,cache,identity load⟩

def Last (sys : System World Q R) (g : ModuleJSON.Graph) (s : World) (r : ModuleJSON.Result) :=
  match g.root.thenCall with
  | some f => Asynchronous sys g f s r
  | none => r.receipt = none ∧
    ∃ before a, g.root.steps = before ++ [a] ∧
      Flow.Runs sys (ModuleJSONRun.finish ⟨g,g.root,none⟩ before a) s r.passed r.after

theorem last_iff : Last sys g s r ↔ Observed g s r := by
  unfold Last Observed
  cases g.root.thenCall with
  | some => exact delivered_iff
  | none =>
    constructor
    · rintro ⟨receipt,pre,a,eq,run⟩
      obtain ⟨u,prior,last⟩ := ModuleJSONRun.finish_iff.mp run
      exact ⟨receipt,pre,a,u,eq,prior,last⟩
    · rintro ⟨receipt,pre,a,u,eq,prior,last⟩
      exact ⟨receipt,pre,a,eq,ModuleJSONRun.finish_iff.mpr ⟨u,prior,last⟩⟩

def Evaluation (sys : System World Q R) (g : ModuleJSON.Graph) (r : ModuleJSON.Result) :=
  Modules.Links g.db g.root.file .ready ∧
  ∃ s, Flow.Runs sys (Flow.Series.compile (ModuleJSONRun.dependency g) g.loaded.deps)
    (ModuleJSON.start g) () s ∧ Last sys g s r

theorem executed_iff : Evaluation sys g r ↔ Execution g r := by
  constructor
  · rintro ⟨link,t,prior,last⟩
    exact ⟨link,t,ModuleJSONRun.imports_iff.mp prior,last_iff.mp last⟩
  · rintro ⟨link,t,prior,last⟩
    exact ⟨link,t,ModuleJSONRun.imports_iff.mpr prior,last_iff.mpr last⟩

theorem result (loader : System Loaded Q R) (sys : System World Q R)
    {mode files b} : ModuleJSON.Outcome mode files b ↔
    ∃ g r, ModuleJSONLoad.decodeFiles loader mode files g ∧ Evaluation sys g r ∧ r.passed = b := by
  constructor
  · rintro ⟨g,r,read,run,b⟩
    exact ⟨g,r,ModuleJSONLoad.files_iff.mpr read,executed_iff.mpr run,b⟩
  · rintro ⟨g,r,read,run,b⟩
    exact ⟨g,r,ModuleJSONLoad.files_iff.mp read,executed_iff.mp run,b⟩

def GraphObservation (loader : System Loaded Q R) (sys : System World Q R)
    (mode : ModuleJSON.Mode) (files : List Modules.File) : Prop :=
  ∃ g r, ModuleJSONLoad.decodeFiles loader mode files g ∧ Evaluation sys g r ∧ r.passed = true

theorem file (loader : System Loaded Q R) (sys : System World Q R)
    {mode files} : ModuleJSON.Pass mode files ↔ GraphObservation loader sys mode files :=
  result loader sys

end JsProof.JSCert.Registered.ModuleJSONFile
