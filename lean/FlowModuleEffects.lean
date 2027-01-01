import Test262ModuleEffects
import FlowLinear
import FlowSeries

/-!
Evaluate an ordered graph with a separate plan for each module and
one transition per source action. Keep the relational linking and
ordering evidence. Its executable search bounds are only needed by
the source checker, never assumed for an arbitrary derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleEffectsComposition
open ModuleLive (UnitSource Graph database instantiate Orders exactOrder)
open ModuleEffects (Model actionsFor projected)
open Flow.Linear (machine fetch expansion)
open Flow (Runs)
open Flow.VM (start)

variable {P A W : Type} (m : Model P A W)

def command (db : Modules.Table) (owner : String) (a : A) : Flow.Linear.Code W Unit :=
  .read fun s => fetch (m.step db owner s a) fun t => .write t (.done ())

def body (db : Modules.Table) (owner : String) (xs : List A) :=
  Flow.Series.compile (command m db owner) xs

def unitPlan (us : List P) (db : Modules.Table) (src : UnitSource) : Flow.Linear.Code W Unit :=
  fetch (actionsFor m src us) (body m db src.name)

def compile (us : List P) (db : Modules.Table) (sorted : Graph) :=
  Flow.Series.compile (unitPlan m us db) sorted

def Trace (us : List P) (db : Modules.Table) (s : W) (sorted : Graph) (t : W) : Prop :=
  Flow.VM.Trace expansion (start (compile m us db sorted) s) (start (.done ()) t)

def Evaluated (us : List P) (entry : String) (last : W) : Prop :=
  ∃ env sorted,
    Modules.Links (database (projected m us)) entry .ready ∧
    instantiate (database (projected m us)) (projected m us) = some env ∧
    Orders (projected m us) [] [.visit entry] sorted ∧
    exactOrder (projected m us) sorted = true ∧
    Trace m us (database (projected m us)) (m.start env) sorted last

variable {us : List P} {db : Modules.Table} {owner entry : String}
  {xs ys : List A} {s t : W} {src : UnitSource} {g h : Graph}

theorem command_iff {a : A} :
    Runs machine (command m db owner a) s () t ↔ m.step db owner s a = some t := by
  rw [command,Runs.read_iff]
  cases m.step db owner s a with
  | none =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad
  | some u =>
    rw [fetch,Runs.write_iff,Runs.done_iff,and_iff_right rfl]
    exact (Option.some.injEq _ _).symm.to_iff

theorem body_iff : Runs machine (body m db owner xs) s () t ↔
    ModuleEffects.Steps m db owner s xs t :=
  (Flow.Series.execute (run := m.step db owner) (command_iff m)).trans
    ⟨ModuleEffects.steps m,ModuleEffects.Steps.result m⟩

theorem body_append : Runs machine (body m db owner (xs ++ ys)) s () t ↔
    ∃ mid, Runs machine (body m db owner xs) s () mid ∧
      Runs machine (body m db owner ys) mid () t := Flow.Series.append

theorem unit_iff : Runs machine (unitPlan m us db src) s () t ↔
    ModuleEffects.execute m us db s src = some t := by
  rw [unitPlan,ModuleEffects.execute]
  cases actionsFor m src us with
  | none =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad
  | some code => exact Flow.Series.execute (run := m.step db src.name) (command_iff m)

theorem located (run : Runs machine (unitPlan m us db src) s () t) :
    ∃ u, u ∈ us ∧ m.project u = src ∧ Runs machine (body m db src.name (m.body u)) s () t := by
  rw [unit_iff,ModuleEffects.execute] at run
  obtain ⟨code,found,done⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨u,mem,same,rfl⟩ := ModuleEffects.located m found
  exact ⟨u,mem,same,(body_iff m).mpr (ModuleEffects.steps m done)⟩

theorem trace_iff : Trace m us db s g t ↔ ModuleEffects.Runs m us db s g t :=
  Flow.VM.execution_iff.trans <|
    (Flow.Series.execute (run := ModuleEffects.execute m us db) (unit_iff m)).trans
      ⟨ModuleEffects.runs m,ModuleEffects.Runs.result m⟩

theorem append : Trace m us db s (g ++ h) t ↔
    ∃ mid, Trace m us db s g mid ∧ Trace m us db mid h t :=
  Flow.Series.trace_append

theorem evaluated_iff : Evaluated m us entry t ↔ ModuleEffects.Evaluated m us entry t := by
  constructor
  · rintro ⟨env,sorted,link,init,order,exactly,trace⟩
    exact ⟨env,sorted,link,init,order,exactly,(trace_iff m).mp trace⟩
  · rintro ⟨env,sorted,link,init,order,exactly,run⟩
    exact ⟨env,sorted,link,init,order,exactly,(trace_iff m).mpr run⟩

theorem sound (ok : ModuleEffects.complete m us entry = some t) : Evaluated m us entry t :=
  (evaluated_iff m).mpr (ModuleEffects.complete_sound m ok)

theorem unique (a : Evaluated m us entry s) (b : Evaluated m us entry t) : s = t :=
  ModuleEffects.Evaluated.unique m ((evaluated_iff m).mp a) ((evaluated_iff m).mp b)

end JsProof.Test262.ModuleEffectsComposition
