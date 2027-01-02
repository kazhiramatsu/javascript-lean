import JModelModuleGoalRead
import JModelModuleMetaJobs
import JModelModulePlanned

/-!
The default metadata host supplies no conversion hooks. An attempted
conversion therefore creates a rejected native promise without starting
a host import. Inspect the original lexical slot before installation and
the extended binding afterwards. Recovery follows the synchronous body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MetaFile
open Test262 Test262.DynamicMeta
open Flow (Runs System)

variable {W Q R V A B : Type} {sys : System W Q R} {s : W}
  {jobs : System (Pool × V) A B} {v : V}
  {f : Modules.File} {r : DynamicMeta.Result} {files : List Modules.File}

def Executed (sys : System W Q R) (s : W) (jobs : System (Pool × V) A B) (v : V)
    (f : Modules.File) (r : DynamicMeta.Result) :=
  Modules.fileFormat f.name = some .javascript ∧
  Runs sys (GoalRead.readAs Modules.tokenizeModule parse f.source) s r.program s ∧
  ModulePlanned.Executed model [⟨f.name,r.program⟩] f.name r.world ∧
  r.world.current = some r.job ∧ MetaJobs.Processed jobs v r.job r.out

theorem executed_iff : Executed sys s jobs v f r ↔ verify f = some r := by
  rw [Executed,GoalRead.read_iff,and_iff_left rfl,ModulePlanned.executed_iff,
    MetaJobs.processed_iff,verify]
  constructor
  · rintro ⟨format,readText,ran,job,done⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
    · rw [guard,ite_eq_left (decide_eq_true format)]
      rfl
    · exact Objects.Assign.bind_some_iff.mpr ⟨r.program,readText,Objects.Assign.bind_some_iff.mpr
        ⟨r.world,ran,Objects.Assign.bind_some_iff.mpr
          ⟨r.job,job,Objects.Assign.bind_some_iff.mpr ⟨r.out,done,rfl⟩⟩⟩⟩
  · intro h
    obtain ⟨_,format,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨p,reads,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨w,ran,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨j,job,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨out,done,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact ⟨of_decide_eq_true (DynamicArgument.guard_ok format),reads,ran,job,done⟩

def GraphObservation (sys : System W Q R) (s : W) (jobs : System (Pool × V) A B) (v : V) (files : List Modules.File) : Prop :=
  ∃ f r, files = [f] ∧ Executed sys s jobs v f r

theorem file (sys : System W Q R) (s : W) (jobs : System (Pool × V) A B) (v : V) :
    DynamicMeta.Pass files ↔ GraphObservation sys s jobs v files := by
  unfold GraphObservation
  constructor
  · rintro ⟨f,r,eq,ok,_⟩
    exact ⟨f,r,eq,executed_iff.mpr ok⟩
  · rintro ⟨f,r,eq,h⟩
    exact ⟨f,r,eq,executed_iff.mp h,prepared (executed_iff.mp h)⟩

theorem binding (h : Executed sys s jobs v f r) :
    ModuleLive.localRead r.world.slots ⟨f.name,r.program.promise⟩ =
      some (.raised .reference) ∧
    stored r.world ⟨f.name,r.program.promise⟩ = some 0 ∧
    r.job = ⟨failed f.name,listening⟩ := by
  have p := prepared (executed_iff.mp h)
  exact ⟨p.slotBefore,p.slotAfter,p.job⟩

theorem recovery (h : Executed sys s jobs v f r) :
    ∃ pending, issue f.name = some pending ∧ pending.tasks.unhandled = [0] ∧
      DynamicNativePromise.resolve pending.tasks 0 = some 0 ∧
      attach pending.tasks = some r.job.tasks ∧ r.job.tasks.unhandled = [] ∧
      Runs jobs (MetaJobs.callback r.job.store) (r.job.tasks,v) () (recovered,v) ∧
      Runs jobs MetaJobs.notify (recovered,v) (.scalar .undef) (r.out.tasks,v) ∧
      r.out.calls = [[.scalar .undef]] ∧
      r.out.tasks.lookup 0 = some (.settled (failure 14)) ∧
      r.out.tasks.unhandled = [] ∧ r.out.tasks.queue = [] := by
  have p := prepared (executed_iff.mp h)
  have w := p.witnessed
  rw [p.job,p.finished]
  exact ⟨DynamicMeta.pending f.name,w.creation.reply,w.creation.transient.2,w.identity,w.listener,
    w.cleared,MetaJobs.callback_iff.mpr ⟨w.caught,rfl⟩,
    MetaJobs.notify_iff.mpr ⟨w.notify,rfl⟩,w.calls,w.original,w.quiet⟩

end JsProof.JSCert.Registered.MetaFile
