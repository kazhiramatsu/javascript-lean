import JModelModuleResourceScope
import Test262ModuleResourceEffects

/-!
Two writes install the initial flag and the captured receiver. After
method selection and its sequence of awaits, the assignment affects the
owner's cell. A provider exposes the new flag and the same resource to
its importer only after the scope has completed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ResourceHooks
open Test262 Test262.ModuleResource
open Test262.ModuleTree (World put)
open Flow (Runs)
open Flow.Linear (Code machine effect)
open ResourceScopes (Exited exited_iff)

variable {s : ModuleResource.Source} {w t : World} {events : List Event}

def write (ref : ModuleTree.Cell) (v : Test262.Async.Value) : Code World Unit :=
  .read fun h => .write (put h ref v) (.done ())

def setup (s : ModuleResource.Source) : Code World Unit :=
  (write (disposed s) (flag s.hook.initial)).bind fun _ => write (resource s) (.object 0)

def access (f : World → Option Test262.Async.Value) : Code World Test262.Async.Value :=
  .read fun h => Flow.Linear.fetch (f h) .done

theorem access_iff {f : World → Option Test262.Async.Value} {v : Test262.Async.Value} :
    Runs machine (access f) w v t ↔ f w = some v ∧ w = t := by
  rw [access,Runs.read_iff]
  cases h : f w with
  | none =>
    constructor
    · intro run; cases run
    · rintro ⟨bad,_⟩; cases bad
  | some value =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨same,rfl⟩; cases same; exact .done

theorem setup_iff : Runs machine (setup s) w () t ↔ install s w = t := by
  rw [Flow.Linear.runs_iff]
  change some ((),install s w) = some ((),t) ↔ _
  constructor <;> intro h <;> cases h <;> rfl

theorem assignment_iff :
    Runs machine (write (disposed s) (flag s.hook.assignment)) (install s w) () t ↔
      mark s w = t := by
  rw [Flow.Linear.runs_iff]
  change some ((),mark s w) = some ((),t) ↔ _
  constructor <;> intro h <;> cases h <;> rfl

def Read (w : World) (ref : ModuleTree.Cell) (v : Test262.Async.Value) : Prop :=
  Runs machine (access fun h => ModuleTree.read h ref) w v w

theorem read_iff {ref : ModuleTree.Cell} {v : Test262.Async.Value} :
    Read w ref v ↔ ModuleTree.read w ref = some v :=
  ⟨fun h => (access_iff.mp h).1, fun h => access_iff.mpr ⟨h,rfl⟩⟩

def Dispose (s : ModuleResource.Source) (w t : World) : Prop :=
  ∃ u, Runs machine (setup s) w () u ∧
    Read u (disposed s) (flag s.hook.before) ∧ Read u (disposed s) (flag s.hook.inside) ∧
    s.hook.before = false ∧ s.hook.inside = false ∧ Read u (resource s) (.object 0) ∧
    Exited s.hook.mode s.hook.waits .undef ∧
    Runs machine (write (disposed s) (flag s.hook.assignment)) u () t ∧
    Read t (disposed s) (flag true) ∧ Read t (resource s) (.object 0) ∧
    ¬ Read t (disposed s) (flag s.hook.inside)

theorem dispose_iff : Dispose s w t ↔ Disposal s w ∧ mark s w = t := by
  constructor
  · rintro ⟨u,first,before,inside,b,i,self,run,step,after,kept,once⟩
    cases setup_iff.mp first
    cases assignment_iff.mp step
    exact ⟨⟨read_iff.mp before,read_iff.mp inside,⟨b,i⟩,read_iff.mp self,exited_iff.mp run,
      read_iff.mp after,read_iff.mp kept,fun h => once (read_iff.mpr h)⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,setup_iff.mpr rfl,read_iff.mpr h.before,read_iff.mpr h.inside,h.once.1,h.once.2,
      read_iff.mpr h.thisArg,exited_iff.mpr h.executed,assignment_iff.mpr rfl,
      read_iff.mpr h.assigned,read_iff.mpr h.retained,fun k => h.rejects_repeat (read_iff.mp k)⟩

def Imported (s : ModuleResource.Source) (t : World) (x : String) (v : Test262.Async.Value) : Prop :=
  Runs machine (access fun h => ModuleTree.fetch (db s) (client s) h x) t v t

def Finish (s : ModuleResource.Source) (w : World) (events : List Event) : Prop :=
  ∃ t, Dispose s w t ∧
    match s.hook.site with
    | .self => events = .body false :: .invoke call false ::
        (s.hook.waits.map Event.resume ++ .assign true :: .done :: completion s.hook.mode)
    | .provider =>
      Imported s t "disposed" (flag true) ∧ Imported s t "resource" (.object 0) ∧
      events = .body false :: .invoke call false ::
        (s.hook.waits.map Event.resume ++ .assign true ::
          (completion s.hook.mode ++ [.imported true,.done]))

theorem finish_iff : Finish s w events ↔ Completes s w events := by
  constructor
  · rintro ⟨t,done,trace⟩
    obtain ⟨h,rfl⟩ := dispose_iff.mp done
    cases site : s.hook.site <;> rw [site] at trace
    · cases trace
      exact .own site h
    · obtain ⟨flagValue,same,rfl⟩ := trace
      exact .exported site h (access_iff.mp flagValue).1 (access_iff.mp same).1
  · intro h
    cases h with
    | own site run =>
      refine ⟨_,dispose_iff.mpr ⟨run,rfl⟩,?_⟩
      rw [site]
    | exported site run value ref =>
      refine ⟨_,dispose_iff.mpr ⟨run,rfl⟩,?_⟩
      rw [site]
      exact ⟨access_iff.mpr ⟨value,rfl⟩,access_iff.mpr ⟨ref,rfl⟩,rfl⟩

theorem counts (h : Finish s w events) : count events = ⟨1,1,1,1⟩ :=
  exactly_once (finish_iff.mp h)

def Checked (s : ModuleResource.Source) : Prop :=
  Linked s ∧ ∀ w, Finish s w (transcript s)

theorem checked_iff : Checked s ↔ Verified s := by
  constructor
  · rintro ⟨link,all⟩
    refine ⟨link,?_,fun w => finish_iff.mp (all w)⟩
    intro w
    obtain ⟨_,dispose,_⟩ := all w
    exact (dispose_iff.mp dispose).1
  · intro h
    exact ⟨h.linked,fun w => finish_iff.mpr (h.complete w)⟩

end JsProof.JSCert.Registered.ResourceHooks
