import FlowModuleEffects
import FlowModuleLiveDeclare
import FlowLinearPrefix

/-!
Programs for module extensions. The projected graph determines the
bindings and execution order. At run time the matching source contributes
its full action list, including operations hidden from the linker. Each
extension can supply a compound plan for an action. Declarations and
the resulting body use one VM trace with the binding snapshot preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModulePrograms
open ModuleLive (Env Graph UnitSource database Orders exactOrder)
open ModuleEffects (Model actionsFor projected)
open Flow.Linear (machine expansion fetch)
open Flow (Runs)

variable {P A W : Type}

structure Actions (m : Model P A W) where
  plan : Modules.Table → String → A → Flow.Linear.Code W Unit
  runs : ∀ {db owner s a t}, Runs machine (plan db owner a) s () t ↔ m.step db owner s a = some t

variable {m : Model P A W} (ops : Actions m)

def body (db : Modules.Table) (owner : String) :=
  Flow.Series.compile (ops.plan db owner)

def unitPlan (us : List P) (db : Modules.Table) (src : UnitSource) :=
  fetch (actionsFor m src us) (body ops db src.name)

def commands (us : List P) (db : Modules.Table) :=
  Flow.Series.compile (unitPlan ops us db)

def bodies (us : List P) (db : Modules.Table) (s : W) (sorted : Graph) (t : W) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (commands ops us db sorted) s)
    (Flow.VM.start (.done ()) t)

def instantiate (g : Graph) : Flow.Linear.Code Env Env :=
  (ModuleLiveComposition.instantiate (database g) g).bind fun _ => .read fun s => .done s

def execute (us : List P) (sorted : Graph) (env : Env) : Flow.Linear.Code W Unit :=
  .write (m.start env) (commands ops us (database (projected m us)) sorted)

def program (us : List P) (sorted : Graph) :=
  Flow.LinearPrefix.compile (instantiate (projected m us)) (execute ops us sorted)

def Trace (us : List P) (sorted : Graph) (env : Env) (last : W) : Prop :=
  Flow.VM.Trace (Flow.LinearPrefix.expansion expansion)
    (Flow.VM.start (program ops us sorted) ([],m.start []))
    (Flow.VM.start (.done (env,())) (env,last))

def Evaluated (us : List P) (entry : String) (last : W) : Prop :=
  let g := projected m us
  Modules.Links (database g) entry .ready ∧
  ∃ env sorted, Orders g [] [.visit entry] sorted ∧ exactOrder g sorted = true ∧
    Trace ops us sorted env last

variable {us : List P} {db : Modules.Table} {owner entry : String} {g h : Graph}
  {s t : W} {xs ys : List A} {src : UnitSource} {env : Env}

theorem body_iff : Runs machine (body ops db owner xs) s () t ↔
    ModuleEffects.Steps m db owner s xs t :=
  (Flow.Series.execute (run := m.step db owner) ops.runs).trans
    ⟨ModuleEffects.steps m,ModuleEffects.Steps.result m⟩

theorem body_append : Runs machine (body ops db owner (xs ++ ys)) s () t ↔
    ∃ mid, Runs machine (body ops db owner xs) s () mid ∧
      Runs machine (body ops db owner ys) mid () t := Flow.Series.append

theorem unit_iff : Runs machine (unitPlan ops us db src) s () t ↔
    ModuleEffects.execute m us db s src = some t := by
  rw [unitPlan,ModuleEffects.execute]
  cases actionsFor m src us with
  | none => constructor <;> intro h <;> cases h
  | some code => exact Flow.Series.execute (run := m.step db src.name) ops.runs

theorem located (h : Runs machine (unitPlan ops us db src) s () t) :
    ∃ p, p ∈ us ∧ m.project p = src ∧ Runs machine (body ops db src.name (m.body p)) s () t := by
  rw [unit_iff,ModuleEffects.execute] at h
  obtain ⟨code,found,run⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨p,mem,eq,rfl⟩ := ModuleEffects.located m found
  exact ⟨p,mem,eq,(body_iff ops).mpr (ModuleEffects.steps m run)⟩

theorem bodies_iff : bodies ops us db s g t ↔ ModuleEffects.Runs m us db s g t :=
  Flow.VM.execution_iff.trans <|
    (Flow.Series.execute (run := ModuleEffects.execute m us db) (unit_iff ops)).trans
      ⟨ModuleEffects.runs m,ModuleEffects.Runs.result m⟩

theorem append : bodies ops us db s (g ++ h) t ↔
    ∃ mid, bodies ops us db s g mid ∧ bodies ops us db mid h t := Flow.Series.trace_append

theorem instantiate_iff :
    Runs machine (instantiate g) [] env env ↔ ModuleLiveComposition.Created (database g) [] g env := by
  rw [instantiate,Flow.Runs.bind_iff,ModuleLiveComposition.Created,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,u,init,last⟩
    rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at last
    exact last.2 ▸ init
  · intro init
    exact ⟨(),env,init,.read .done⟩

theorem trace_iff : Trace ops us g env t ↔
    ModuleLive.instantiate (database (projected m us)) (projected m us) = some env ∧
      ModuleEffects.Runs m us (database (projected m us)) (m.start env) g t := by
  rw [Trace,program,Flow.LinearPrefix.trace_iff,Flow.VM.execution_iff,
    instantiate_iff,ModuleLiveComposition.instantiate_iff,← bodies_iff ops]
  rw [execute,Flow.VM.execution_iff,Flow.Runs.write_iff,bodies,Flow.VM.execution_iff]

theorem evaluated_iff : Evaluated ops us entry t ↔ ModuleEffects.Evaluated m us entry t := by
  constructor
  · rintro ⟨link,env,order,sorted,exactly,trace⟩
    obtain ⟨init,run⟩ := (trace_iff ops).mp trace
    exact ⟨env,order,link,init,sorted,exactly,run⟩
  · rintro ⟨env,order,link,init,sorted,exactly,run⟩
    exact ⟨link,env,order,sorted,exactly,(trace_iff ops).mpr ⟨init,run⟩⟩

theorem refines : Evaluated ops us entry t ↔ ModuleEffectsComposition.Evaluated m us entry t :=
  (evaluated_iff ops).trans (ModuleEffectsComposition.evaluated_iff m).symm

theorem unique {other : Actions m} {u : W} (x : Evaluated ops us entry t)
    (y : Evaluated other us entry u) : t = u :=
  ModuleEffects.Evaluated.unique m ((evaluated_iff ops).mp x) ((evaluated_iff other).mp y)

end JsProof.Test262.ModulePrograms
