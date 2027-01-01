import FlowModuleDeferredGraphInitial
import FlowModuleReady

/-!
Synchronous activation checks readiness before the first visit. A
deferred import's "then" is absent and bypasses both searches. A
regular string lookup threads the resulting module state back to
the root without changing the caller's captured namespace aliases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (inputs fuel Context)

def activate (p : Graph) (x : String) : Code World Unit :=
  .read fun w =>
    (ModuleReadyComposition.ready (inputs p w) x).bind fun ok =>
      insist ok <|
        (walk p (fuel p) [.visit x []]).bind fun _ => .read fun t =>
          insist (quiet t && t.finished.contains x) (.done ())

theorem activate_eq (p x w) :
    effect (activate p x) w = (ModuleDeferredGraph.activate p w x).map (Prod.mk ()) := by
  rw [activate,effect,Flow.Linear.sequence,ModuleReadyComposition.ready_eq,
    ModuleDeferredGraph.activate]
  rcases ModuleSync.ready (inputs p w) x with _|(_|_)
  · rfl
  · rfl
  · change effect (Flow.Plan.bind _ _) w =
      Option.map _ (Option.bind (ModuleDeferredGraph.walk _ _ _ _) _)
    rw [Flow.Linear.sequence,walk_eq]
    cases ModuleDeferredGraph.walk _ _ _ _ with
    | none => rfl
    | some t =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
      rw [effect]
      cases quiet t && t.finished.contains x <;> rfl

theorem reused_body (p : Graph) {w : World} {x : String}
    (started : w.started.contains x = true) (finished : w.finished.contains x = true)
    (empty : quiet w = true) :
    Runs machine (activate p x) w () w := by
  rw [Flow.Linear.runs_iff,activate_eq,ModuleDeferredGraph.reenter started finished empty]
  rfl

def read (p : Graph) (x key : String) : Code Context ModuleDeferredGraph.Value :=
  .read fun s =>
    fetch (ModuleDeferredGraph.owner p s x) fun m =>
      match ModuleDeferred.mapped (.name key) with
      | none => .done (.scalar .undef)
      | some k =>
        (isolate s.world (activate p m)).bind fun result =>
          fetch (p.find m) fun d =>
            fetch (ModuleDeferredGraph.exported d k) fun v =>
              .write {s with world := result.2} (.done v)

theorem read_eq (p x key s) :
    effect (read p x key) s = (ModuleDeferredGraph.read p s x key).map Prod.swap := by
  rw [read,effect,ModuleDeferredGraph.read]
  cases ModuleDeferredGraph.owner _ _ _ with
  | none => rfl
  | some m =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    cases ModuleDeferred.mapped _ with
    | none => rfl
    | some k =>
      dsimp only
      rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,activate_eq]
      cases ModuleDeferredGraph.activate _ _ _ with
      | none => rfl
      | some t =>
        cases p.find m with
        | none => rfl
        | some d =>
          dsimp only [fetch,Option.map,Option.bind_eq_bind,Option.bind]
          cases ModuleDeferredGraph.exported d k <;> rfl

variable {p : Graph} {s t : Context} {x key : String} {v : ModuleDeferredGraph.Value}

theorem read_iff : Runs machine (read p x key) s v t ↔
    ModuleDeferredGraph.read p s x key = some (t,v) := by
  rw [Flow.Linear.runs_iff,read_eq]
  rcases ModuleDeferredGraph.read _ _ _ _ with _|⟨_,_⟩ <;>
    constructor <;> intro h <;> cases h <;> rfl

theorem demand (run : Runs machine (read p x key) s v t) {k}
    (mapped : ModuleDeferred.mapped (.name key) = some k) :
    ∃ m, ModuleDeferredGraph.owner p s x = some m ∧
      ModuleSync.Checks (inputs p s.world) [] [m] true ∧
      Walks p s.world [.visit m []] t.world ∧ quiet t.world = true ∧
      t.world.finished.contains m = true := by
  obtain ⟨m,bound,safe,walked,rest⟩ := ModuleDeferredGraph.demand mapped (read_iff.mp run)
  exact ⟨m,bound,safe,walks_iff.mpr walked,rest⟩

end JsProof.Test262.ModuleDeferredGraphComposition
