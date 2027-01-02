import JModelModuleUpdateProvider
import FlowModuleGlobalCommand

/-!
The consumer recovers the captured global as receiver, looks up the
installed closure by key, writes through the saved address, and declares
its own default. Its module environment is separate from the provider's.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateConsumer
open Test262 Test262.DynamicUpdate
open UpdateOpen UpdateProvider
open ModuleLive (Env)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {p : Provider} {s : First} {u : Last} {c : Consumer}

theorem observedUnit {α : Type} {e : Option α} {t : α} :
    e.map (Prod.mk ()) = some ((),t) ↔ e = some t := by
  cases e with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some v => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

def Alias (c : Consumer) (e : Env) (a : ModuleGlobal.World) :=
  Runs machine (ModuleGlobalComposition.command ModuleGlobal.standard c.db c.name
      (.capture c.alias .functionCall)) ⟨e,[],0⟩ () a ∧
    Runs machine (ModuleGlobalComposition.access ModuleGlobal.standard c.name (.alias c.alias)) a () a

theorem alias_iff {e a} : Alias c e a ↔ capture c e = some a ∧ receiver c a = some a := by
  rw [Alias,ModuleGlobalComposition.command_iff,Flow.Linear.runs_iff,
    ModuleGlobalComposition.access_eq,observedUnit]
  rfl

def Write (s : First) (c : Consumer) (t : Env) :=
  ∃ cl, s.fn.find c.property = some cl ∧
    Runs machine (ModuleLiveComposition.discard
      (ModuleLiveComposition.assign cl.target (.scalar c.argument))) s.locals () t

theorem write_iff {t} : Write s c t ↔
    ModuleLive.normal (invoke s.fn c.property s.locals c.argument) = some t := by
  rw [Write,invoke]
  constructor
  · rintro ⟨cl,found,wrote⟩
    rw [Flow.Linear.runs_iff,ModuleLiveComposition.discard_eq,
      ModuleLiveComposition.assign_eq,observedUnit] at wrote
    rw [found]
    exact wrote
  · cases found : s.fn.find c.property with
    | none => intro h; cases h
    | some cl =>
      intro ok
      refine ⟨cl,rfl,?_⟩
      rw [Flow.Linear.runs_iff,ModuleLiveComposition.discard_eq,
        ModuleLiveComposition.assign_eq,observedUnit]
      exact ok

def Changed (s : First) (c : Consumer) (u : Last) :=
  ∃ e a, Open c.code e ∧ Alias c e a ∧ Write s c u.first ∧
    Runs machine (ModuleLiveComposition.command c.db c.name (declaring c)) a.locals () u.second ∧
    Member c.db c.name "default" u.second (.scalar c.exported)

theorem changed_iff : Changed s c u ↔ consume s c = some u := by
  unfold consume
  constructor
  · rintro ⟨e,a,openC,alias,changed,step,observed⟩
    obtain ⟨captured,received⟩ := alias_iff.mp alias
    refine bind_some_iff.mpr ⟨_,open_iff.mp openC,?_⟩
    refine bind_some_iff.mpr ⟨_,captured,?_⟩
    refine bind_some_iff.mpr ⟨_,received,?_⟩
    refine bind_some_iff.mpr ⟨_,write_iff.mp changed,?_⟩
    refine bind_some_iff.mpr ⟨_,ModuleLiveComposition.command_iff.mp step,?_⟩
    exact bind_some_iff.mpr ⟨(),by rw [decide_eq_true (member_iff.mp observed)];rfl,rfl⟩
  · intro ok
    obtain ⟨e,start,ok⟩ := bind_some_iff.mp ok
    obtain ⟨a,install,ok⟩ := bind_some_iff.mp ok
    obtain ⟨r,received,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,call,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,step,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,test,ok⟩ := bind_some_iff.mp ok
    cases ok
    have eq := (accesses received).2
    subst r
    exact ⟨e,a,open_iff.mpr start,alias_iff.mpr ⟨install,received⟩,
      write_iff.mpr call,ModuleLiveComposition.command_iff.mpr step,
      member_iff.mpr (of_decide_eq_true (DynamicArgument.guard_ok test))⟩

theorem store (first : Launched p s) (last : Changed s c u) :
    c.property = p.property ∧ u.first = replace s.fn s.locals c.argument ∧
    (∀ x, x ≠ p.address → ModuleLive.slot x u.first = ModuleLive.slot x s.locals) ∧
    Member p.db p.name p.field u.first (.scalar c.argument) := by
  have ready := begun (launched_iff.mp first)
  have step := applied ready (changed_iff.mp last)
  exact ⟨step.shared,step.called.exactStore,fun _ h => step.stable ready h,member_iff.mpr step.current⟩

end JsProof.JSCert.Registered.UpdateConsumer
