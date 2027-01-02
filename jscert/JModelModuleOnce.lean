import JModelModuleLogic
import JModelModuleOnceRead
import JModelModuleOnceDone

/-!
An external fixture, a module importing itself and a script importing
itself as a module share the single-record host assumption. Preserve
the original helper counts, final global write, namespace and every
interleaving that respects the two observed client orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceFile

attribute [local congr] ModuleLogic.witness
open Test262 Test262.DynamicOnce
open Flow (System Runs)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {k : Profile} {name : String} {p : Client} {w : World}
  {strict : Bool} {files : List Modules.File}

def Body (k : Profile) (name : String) (p : Client) (w : World) :=
  DynamicOnce.script k p.property = some (before p.property k) ∧
  OnceCache.Eval k name p w ∧ w.global.helpers = k.helpers ∧
  w.listeners = k.listeners ∧
  ModuleLive.lookup (namespaceTable k name p) name "then" = some .absent ∧
  Runs machine (ModuleLiveComposition.read ⟨name,ModuleLive.namespaceKey⟩) w.global.locals
    (.value (.space name)) w.global.locals ∧
  ModuleGlobal.readData p.property w.global.props = some (k.value p) ∧
  Harness.same (k.value p) (number p.expected) = true

theorem body_iff : Body k name p w ↔ execute k name p = some w ∧ Effects k name p w := by
  rw [Body,OnceCache.eval_iff,ModuleLiveComposition.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨init,run,c,d,e,f,g,h⟩
    exact ⟨run,init,ran run,c,d,e,f,g,h⟩
  · rintro ⟨run,h⟩
    exact ⟨h.initial,run,h.helperCount,h.observes,h.noThen,h.namespaceValue,h.post,h.expected⟩

def ClientRun (sys : System W Q R) (s : W) (k : Profile) (strict : Bool)
    (files : List Modules.File) (name : String) (p : Client) (w : World) :=
  OnceRead.Sources sys s k strict files name p ∧ Modules.fileFormat name = some .javascript ∧
    Modules.Parse.ascii p.path = some name ∧ Body k name p w ∧
    ∀ a b ids, Answers k a b ids → OnceDone.Served k name p w a b ids

theorem run_iff : ClientRun sys s k strict files name p w ↔ Execution k strict files name p w := by
  rw [ClientRun,OnceRead.sources_iff,body_iff]
  constructor
  · rintro ⟨src,valid,path,⟨run,effects⟩,all⟩
    exact ⟨src,valid,path,run,effects,fun a b ids h =>
      (OnceDone.served_iff (OnceCache.eval_iff.mpr run)).mp (all a b ids h)⟩
  · intro h
    exact ⟨h.sources,h.javascript,h.same,⟨h.once,h.effects⟩,fun a b ids order =>
      OnceDone.complete h.same h.effects order⟩

def ScriptObservation (sys : System W Q R) (s : W) (kind : ScriptKind) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ name p w, ClientRun sys s kind.profile strict files name p w ∧
    DynamicOnce.result kind p = some (.promise 6)

theorem script (sys : System W Q R) (s : W) {kind : ScriptKind} :
    DynamicOnce.Pass kind strict files ↔ ScriptObservation sys s kind strict files := by
  unfold ScriptObservation
  simp only [DynamicOnce.Pass,run_iff]

def GraphObservation (sys : System W Q R) (s : W) (files : List Modules.File) : Prop :=
  ∃ name p w, ClientRun sys s .moduleSelf true files name p w

theorem file (sys : System W Q R) (s : W) :
    DynamicOnce.ModulePass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  simp only [DynamicOnce.ModulePass,Verified,run_iff]

theorem observed (h : ClientRun sys s k strict files name p w) (a b : Schedule) :
    ModuleGlobal.readData p.property w.global.props = some (number p.expected) ∧
      ∃ ids, Answers k a b ids ∧ OnceDone.Served k name p w a b ids ∧
      (loaded w).evaluations = 1 ∧
      (loaded w).promise.lookup 0 = some (.settled ModuleDynamic.returned) :=
  ⟨(run_iff.mp h).post.1,scripted k a b,possible k a b,h.2.2.2.2 a b _ (possible k a b),rfl,rfl⟩

end JsProof.JSCert.Registered.OnceFile
