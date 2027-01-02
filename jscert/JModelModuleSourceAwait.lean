import JModelModuleGoalRead
import JModelModuleSourceWake
import FlowDynamicSourcePhase

/-!
The reserved source is an inert module object. Its supplied-source
continuation preserves any host state without calling the link or
evaluation hooks. The two possible concrete schedules reach the same
final observation after the ignored listener promise is settled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceAwait
open Test262 Test262.ModuleSourceAwait
open ModuleSourceRealm (realm moduleObject wasmProto abstractProto)
open ModuleSourceBinding (sourceRecord reserved)
open SourceSlots (Machine)
open Flow (Runs)
open Flow.Linear (machine)
variable {sys : Machine} {early : Bool} {a b c : Engine}
  {text : String} {p : ModuleSourceAwait.Program} {strict : Bool}

def Steps (early : Bool) (a b c : Engine) :=
  Runs machine (SourceWake.schedule early moduleObject) {} () a ∧
    Runs machine SourceWake.inspect a () b ∧ Runs machine SourceWake.done b () c

theorem steps_iff : Steps early a b c ↔ Success early a b c := by
  constructor
  · rintro ⟨issue,inspect,report⟩
    obtain ⟨x,y,z,witness⟩ := scheduled early
    have eq := Option.some.inj ((SourceWake.schedule_iff.mp issue).symm.trans witness.requested)
    subst x
    have eq := Option.some.inj (((SourceWake.inspect_iff witness.scheduled).mp inspect).symm.trans
      witness.resumed)
    subst y
    have eq := Option.some.inj (((SourceWake.done_iff witness.notified).mp report).symm.trans
      witness.finished)
    subst z
    exact witness
  · intro h
    exact ⟨SourceWake.schedule_iff.mpr h.requested,
      (SourceWake.inspect_iff h.scheduled).mpr h.resumed,
      (SourceWake.done_iff h.notified).mpr h.finished⟩

theorem timing (h : Steps early a b c) :
    a.lookup 1 = some (.settled (response moduleObject)) ∧
    a.queue = [(.inspect,response moduleObject)] ∧
    b.queue = [(.done,completed)] ∧ c.queue = [] ∧ c.unhandled = [] ∧
    c.lookup 2 = some (.settled completed) := by
  have success := steps_iff.mp h
  refine ⟨success.returned,success.scheduled,success.notified,success.clean.1,success.clean.2.1,?_⟩
  let first := (register early moduleObject).getD {}
  let middle := (resume first).getD {}
  let last := (report middle).getD {}
  have issue : register early moduleObject = some first := by cases early <;> rfl
  have wake : resume first = some middle := by cases early <;> rfl
  have finish : report middle = some last := by cases early <;> rfl
  have eq := Option.some.inj (success.requested.symm.trans issue)
  subst a
  have eq := Option.some.inj (success.resumed.symm.trans wake)
  subst b
  rw [Option.some.inj (success.finished.symm.trans finish)]
  cases early <;> rfl

theorem script_iff : Runs sys (GoalRead.readAs (Runtime.tokenize strict) Read.parse text) realm p realm ↔
    Read.Reads strict text p := by
  rw [GoalRead.script_iff]
  constructor
  · rintro ⟨ts,raw,scan,parse⟩
    exact ⟨DynamicDormant.Request.permitted _ _,ts,scan,raw,parse⟩
  · rintro ⟨_,ts,scan,raw,parse⟩; exact ⟨ts,raw,scan,parse⟩

def Evidence (sys : Machine) (text : String) (p : ModuleSourceAwait.Program) :=
  (∀ strict, Runs sys (GoalRead.readAs (Runtime.tokenize strict) Read.parse text) realm p realm) ∧
    Modules.Parse.ascii p.specifier = some reserved ∧
    SourceInspect.Read sys moduleObject p.expected wasmProto abstractProto ∧
    ∀ early, ∃ a b c, Steps early a b c

theorem supplied (api : DynamicSource.Host W) (s : W) :
    Runs machine (DynamicSourceComposition.resume api
      ⟨sourceRecord,some (.object moduleObject)⟩ .source) s (.fulfill (.object moduleObject)) s :=
  DynamicSourceComposition.supplied_source _ _ _ _

theorem received_iff : Evidence sys text p ↔ Received text p := by
  constructor
  · rintro ⟨read,request,checked,all⟩
    refine ⟨fun strict => script_iff.mp (read strict),request,
      fun _ api s => DynamicSourceComposition.resume_iff.mp (supplied api s),
      SourceInspect.read_iff.mp checked,(SourceInspect.inheritance sys).2.2,
      ModuleSourceBinding.instanceOf,?_⟩
    intro early
    obtain ⟨a,b,c,ran⟩ := all early
    exact ⟨a,b,c,steps_iff.mp ran⟩
  · intro h
    refine ⟨fun strict => script_iff.mpr (h.read strict),h.request,SourceInspect.read_iff.mpr h.assertions,?_⟩
    intro early
    obtain ⟨a,b,c,success⟩ := h.queue early
    exact ⟨a,b,c,steps_iff.mpr success⟩

def Observation (sys : Machine) (files : List Modules.File) : Prop :=
  ∃ root p,
    files = [root] ∧ Evidence sys root.source p

theorem file (sys : Machine) (files : List Modules.File) :
    ModuleSourceAwait.Pass files ↔
    Observation sys files := by
  unfold Observation
  constructor
  · rintro ⟨f,p,h,ok⟩; exact ⟨f,p,h,received_iff.mpr ok⟩
  · rintro ⟨f,p,h,ok⟩; exact ⟨f,p,h,received_iff.mp ok⟩

end JsProof.JSCert.Registered.SourceAwait
