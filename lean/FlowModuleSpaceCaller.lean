import FlowModuleSpaceBody

/-!
The caller declares its own names before executing its prelude.
The namespace binding is installed only when the continuation starts,
after the graph finishes in its separate module environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def declare (r : Request) : Code ModuleLive.Env Unit :=
  Flow.Series.compile (ModuleLiveComposition.introduce r.db r.owner)
    ((r.program.pre ++ r.program.body).map Action.project)

def prepare (r : Request) : Code World Unit :=
  (isolate [] (declare r)).bind fun declared =>
    .write {locals := declared.2} <|
      Flow.Series.compile (ModuleNamespaceComposition.command r.db r.owner) r.program.pre

def bindSpace (r : Request) (graph : World) : Code World Unit :=
  .read fun before =>
    insist (decide (before.checks = 0) && decide (graph.checks = 0)) <|
      let locals := ModuleLive.put (before.locals ++ graph.locals) r.binding
        (.direct false (some r.space))
      let s : World := {locals,saved := before.saved ++ graph.saved}
      insist (decide (ModuleNamespace.savedAt r.binding s.saved = none)) <| .write s (.done ())

variable {r : Request} {s t graph : World}

theorem declare_iff {env : ModuleLive.Env} :
    Runs machine (declare r) [] () env ↔
      ((r.program.pre ++ r.program.body).map Action.project).foldlM
        (ModuleLive.introduce r.db r.owner) [] = some env :=
  Flow.Series.execute ModuleLiveComposition.introduce_iff

theorem prepare_iff :
    Runs machine (prepare r) s () t ↔ r.prefixState = some t := by
  rw [prepare,Flow.Runs.bind_iff,Request.prefixState]
  constructor
  · rintro ⟨⟨⟨⟩,env⟩,mid,init,run⟩
    have found := declare_iff.mp (Flow.Linear.isolate_iff.mp init).1
    refine Objects.Assign.bind_some_iff.mpr ⟨env,found,?_⟩
    exact (Flow.Series.execute (run := ModuleNamespace.step r.db r.owner)
      ModuleNamespaceComposition.command_iff).mp (Flow.Runs.write_iff.mp run)
  · intro h
    obtain ⟨env,init,run⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨((),env),s,Flow.Linear.isolate_iff.mpr ⟨declare_iff.mpr init,rfl⟩,
      Flow.Runs.write_iff.mpr ((Flow.Series.execute
        (run := ModuleNamespace.step r.db r.owner) ModuleNamespaceComposition.command_iff).mpr run)⟩

theorem bindSpace_eq (r graph s) :
    effect (bindSpace r graph) s = (r.enter s graph).map (Prod.mk ()) := by
  rw [bindSpace,effect,Request.enter]
  cases (decide (s.checks = 0) && decide (graph.checks = 0)) with
  | false => rfl
  | true =>
    dsimp only [insist,guard,bind,Option.bind,pure,ite_true]
    cases decide (ModuleNamespace.savedAt r.binding (s.saved ++ graph.saved) = none) <;> rfl

theorem bindSpace_iff :
    Runs machine (bindSpace r graph) s () t ↔ r.enter s graph = some t :=
  ModuleLocals.exact_step (bindSpace_eq r graph s)

theorem entered (h : Runs machine (bindSpace r graph) s () t) :
    ModuleNamespace.localValue t r.owner r.program.param = ModuleNamespace.yes (.plain r.space) ∧
      t.checks = 0 := ModuleImportSpace.entered (bindSpace_iff.mp h)

end JsProof.Test262.ModuleSpaceComposition
