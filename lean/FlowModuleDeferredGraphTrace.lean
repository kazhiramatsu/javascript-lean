import FlowModuleDeferredGraphObserve

/-!
A single VM run initializes the graph, drains its reactions and then
runs the root. The receipt keeps the actual history, the dependency
state at the boundary and the full result of the root program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (Context)

def root (p : Graph) (w : World) : Code World Context :=
  (isolate {world := w} (observations p p.root.steps)).bind fun out =>
    insist (quiet out.2.world) <| .write out.2.world (.done out.2)

def program (p : Graph) (n : Nat) : LinearJobs.Code World Job (World × List Job × World × Context) :=
  (LinearJobs.driver processor (prepare p n) quiet).bind fun receipt =>
    .read fun ready =>
      (LinearJobs.embed (root p ready)).bind fun result =>
        .done (receipt.1,receipt.2,ready,result)

def Trace (p : Graph) (jobs : List Job) (w : World) (result : Context) : Prop :=
  ∃ n first, Flow.VM.Trace (LinearJobs.expansion processor)
    (Flow.VM.start (program p n) {}) (Flow.VM.start (.done (first,jobs,w,result)) result.world)

variable {p : Graph} {w : World} {jobs : List Job} {result : Context}

theorem root_iff :
    effect (root p w) w = some (result,result.world) ↔
      ModuleDeferredGraph.Follows p {world := w} p.root.steps result ∧ quiet result.world = true := by
  rw [← Flow.Linear.runs_iff,root,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,t⟩,u,privateRun,exit⟩
    obtain ⟨body,rfl⟩ := Flow.Linear.isolate_iff.mp privateRun
    cases h : quiet t.world with
    | false => rw [h] at exit; cases exit
    | true =>
      rw [h] at exit
      obtain ⟨rfl,_⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp exit)
      exact ⟨observations_iff.mp body,h⟩
  · rintro ⟨run,idle⟩
    refine ⟨((),result),w,Flow.Linear.isolate_iff.mpr ⟨observations_iff.mpr run,rfl⟩,?_⟩
    dsimp only
    rw [idle]
    exact .write .done

theorem trace_iff :
    Trace p jobs w result ↔ Scheduled p jobs w ∧
      ModuleDeferredGraph.Follows p {world := w} p.root.steps result ∧ quiet result.world = true := by
  rw [← root_iff]
  constructor
  · rintro ⟨n,first,trace⟩
    rw [Flow.VM.execution_iff,program,Flow.Runs.bind_iff] at trace
    obtain ⟨⟨a,js⟩,ready,init,more⟩ := trace
    obtain ⟨t,final,ran,done⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp more)
    cases done
    exact ⟨⟨n,_,Flow.VM.execution_iff.mpr init⟩,LinearJobs.embed_iff.mp ran⟩
  · rintro ⟨⟨n,first,init⟩,ran⟩
    exact ⟨n,first,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(first,jobs),w,Flow.VM.execution_iff.mp init,.read (Flow.Runs.bind_iff.mpr
        ⟨result,result.world,LinearJobs.embed_iff.mpr ran,.done⟩)⟩)⟩

theorem Trace.unique {js : List Job} {other : World} {u : Context}
    (left : Trace p jobs w result) (right : Trace p js other u) :
    jobs = js ∧ w = other ∧ result = u := by
  obtain ⟨left,post,_⟩ := trace_iff.mp left
  obtain ⟨right,post',_⟩ := trace_iff.mp right
  obtain ⟨rfl,rfl⟩ := left.unique right
  have r := Flow.Linear.runs_iff.mp (observations_iff.mpr post)
  have r' := Flow.Linear.runs_iff.mp (observations_iff.mpr post')
  exact ⟨rfl,rfl,congrArg Prod.snd (Option.some.inj (r.symm.trans r'))⟩

end JsProof.Test262.ModuleDeferredGraphComposition
