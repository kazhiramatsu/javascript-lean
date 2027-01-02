import JModelModuleDelivery
import JModelModuleRead
import Test262ModuleImportCatch

/-!
A settled import installs one resume job. Its value survives the
normal path. A thrown reason is consumed by the empty catch, which
yields undefined. A pending host operation is outside this theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportCatch
open Test262 Test262.ModuleImportCatch Test262.ModuleImportReaction Values
open Flow (Runs Plan System)
open ModuleDelivery

variable {W Q R : Type} {sys : System (Engine × W) Q R} {w z : W}
  {o : Outcome} {late : Bool} {q t : Engine} {v : Test262.Async.Value}

def finish (o : Outcome) : Plan (Engine × W) Q R Test262.Async.Value :=
  (drain .resume o).bind fun _ =>
    match o with
    | .fulfilled value => .done value
    | .rejected _ => .done (.scalar .undef)

theorem finish_iff : Runs sys (finish o) (q,w) v (t,z) ↔
    Runs sys (drain .resume o) (q,w) () (t,z) ∧ handle (resume o) = .normal v := by
  cases o <;> rw [finish,Runs.bind_iff] <;> constructor
  all_goals
    first
    | rintro ⟨_,u,run,done⟩; cases done; exact ⟨run,rfl⟩
    | rintro ⟨run,eq⟩; cases eq; exact ⟨(),_,run,.done⟩

def Resumed (sys : System (Engine × W) Q R) (w : W) (late : Bool) (o : Outcome) : Prop :=
  ∃ q t value, Installed sys w late .resume o q ∧
    Runs sys (finish o) (q,w) value (t,w) ∧ t.queue = []

theorem resumed_iff : Resumed sys w late o ↔ completes late o := by
  constructor
  · rintro ⟨q,t,value,begun,run,empty⟩
    obtain ⟨beginRun,ready⟩ := installed_iff.mp begun
    obtain ⟨drained,eq⟩ := finish_iff.mp run
    obtain ⟨_,rfl,_⟩ := drain_iff.mp drained
    exact ⟨q,value,beginRun,ready,empty,eq⟩
  · rintro ⟨q,value,beginRun,ready,empty,eq⟩
    exact ⟨q,_,value,installed_iff.mpr ⟨beginRun,ready⟩,
      finish_iff.mpr ⟨drain_iff.mpr ⟨ready.scheduled,rfl,rfl⟩,eq⟩,empty⟩

def GraphObservation (sys : System (Engine × W) Q R) (w : W)
    (files : List Modules.File) : Prop :=
  ModuleRead.Single sys ({},w) statement files
    (fun f specifier => ModuleSourceBinding.unique [f] = true ∧
      Modules.Links (table f) f.name .ready ∧
      ∀ (host : Text → Test262.Async.Outcome) l, (host specifier).supported = true →
        Resumed sys w l (host specifier))

theorem file (sys : System (Engine × W) Q R) (w : W) {files : List Modules.File} :
    ModuleImportCatch.Pass files ↔ GraphObservation sys w files := by
  unfold GraphObservation
  rw [ModuleRead.single_iff]
  constructor
  · rintro ⟨f,request,order,ast,unique,linked,done⟩
    exact ⟨f,request,order,ast,unique,linked,fun host l ok => resumed_iff.mpr (done host l ok)⟩
  · rintro ⟨f,request,order,ast,unique,linked,done⟩
    exact ⟨f,request,order,ast,unique,linked,fun host l ok => resumed_iff.mp (done host l ok)⟩

end JsProof.JSCert.Registered.ImportCatch
