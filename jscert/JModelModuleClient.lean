import JModelModuleRead
import JModelModuleDelivery
import JModelModuleClientSteps

/-!
The helper, function allocation and empty try subcomputations are closed
fragments. They leave the same caller data available to the next reaction.
A missing completion binding is observed by the inherited constructor of
the helper error. Each clause of a guarded program is checked in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleClients
open Test262 Test262.ModuleClient Test262.ModuleImportReaction Values
open Flow (Runs System)
open ModuleClientSteps ModuleDelivery

variable {W Q R : Type} {sys : System (Engine × W) Q R} {w : W}

def localMachine {S : Type} : System S Empty Empty := Flow.plain fun q => nomatch q

def Finished (sys : System (Engine × W) Q R) (w : W) : ModuleClient.Program → Prop
  | .helper =>
    Runs localMachine (invoke true (some Helper.empty)) (0,w) (.reaction normal []) (1,w) ∧
    Delivered sys w normal true false
  | .noDone _ =>
    Runs localMachine (invoke false (some Helper.poison)) (0,w) .testError (0,w) ∧
    ∀ call : Objects.Calls Unit, Objects.get call Helper.failed.2 Helper.failed.1
      (GeneratorMeta.key "constructor") (.object Helper.failed.1) 2 =
        some (.normal (.object 1),Helper.failed.2)
  | .declaration name result expected =>
    Branded localMachine w name ∧ Delivered sys w (Decl.result result) true false ∧
      Harness.same (.text expected) (.text result) = true
  | .guarded first rest =>
    ∀ (S : Type) (k : Clause → TryFlow.Handler S Datum) (s : S),
      Runs localMachine (clauses k (first :: rest)) (s,w) () (s,w)

theorem finished_iff {p : ModuleClient.Program} : Finished sys w p ↔ Observed p := by
  constructor
  · cases p with
    | helper =>
      rintro ⟨run,ready⟩
      exact .helper (invoke_iff.mp run).1 (delivered_iff.mp ready)
    | noDone msg =>
      rintro ⟨run,caught⟩
      exact .noDone msg (invoke_iff.mp run).1 (fun c => Objects.get_iff.mpr (caught c))
    | declaration name result expected =>
      rintro ⟨brand,ready,ok⟩
      have eq := (Harness.same_iff _ _).mp ok
      exact .declaration ⟨branded_iff.mp brand,delivered_iff.mp ready,ok,by cases eq; rfl⟩
    | guarded first rest =>
      intro h
      exact .guarded first rest (skipped _) (fun S k s => (clauses_iff.mp (h S k s)).1)
  · intro h
    cases h with
    | helper run ready => exact ⟨invoke_iff.mpr ⟨run,rfl⟩,delivered_iff.mpr ready⟩
    | noDone _ run caught => exact ⟨invoke_iff.mpr ⟨run,rfl⟩,fun c => Objects.get_iff.mp (caught c)⟩
    | declaration d =>
      exact ⟨branded_iff.mpr d.intrinsic,delivered_iff.mpr d.ready,d.compared⟩
    | guarded _ _ _ exec => exact fun S k s => clauses_iff.mpr ⟨exec S k s,rfl⟩

def GraphObservation (sys : System (Engine × W) Q R) (w : W)
    (k : ModuleClient.Kind) (files : List Modules.File) : Prop :=
  ModuleRead.Single sys ({},w) (Read.read k) files
    (fun _ p => Finished sys w p)

theorem file (sys : System (Engine × W) Q R) (w : W) {k : ModuleClient.Kind}
    {files : List Modules.File} :
    ModuleClient.Pass k files ↔ GraphObservation sys w k files := by
  unfold GraphObservation
  rw [ModuleRead.single_iff]
  constructor
  · rintro ⟨f,p,order,ast,seen⟩
    exact ⟨f,p,order,ast,finished_iff.mpr seen⟩
  · rintro ⟨f,p,order,ast,done⟩
    exact ⟨f,p,order,ast,finished_iff.mp done⟩

end JsProof.JSCert.Registered.ModuleClients
