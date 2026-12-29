import Test262ModuleDeferredObserve

/-!
Check the setup, graph, complete asynchronous dependency evaluation and
every assertion in the importing module. The root has no top-level
await of its own. The final $DONE belongs to the asynchronous harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Modules (File)

def hasDeferred (p : Program) : Bool :=
  (p.root.edges ++ p.deps.flatMap (fun pair => pair.2.edges)).any fun e => e.request.deferred

def usesComparison (p : Program) :=
  p.root.steps.any fun s => match s with | .compare _ => true | _ => false

def asynchronous (p : Program) := p.deps.any fun pair => pair.2.body.async

def valid (p : Program) (done compare : Bool) :=
  p.interface && hasDeferred p && decide (p.root.done = done) &&
    decide (asynchronous p = done) && decide (usesComparison p = compare)

def check (done compare : Bool) (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some (.ready visited) := p.loaded | return false
  let some w := initial p | return false
  let some result := sequence p { world := w } p.root.steps | return false
  return ModuleSourceBinding.unique files && valid p done compare &&
    decide (visited.length = files.length) && decide (Modules.link p.database p.name = some .ready) &&
    quiet result.world

structure Verified (done compare : Bool) (files : List File) (p : Program)
    (w : World) (result : Context) : Prop where
  parsed : Read.Reads files p
  distinct : ModuleSourceBinding.unique files = true
  declarations : p.interface = true
  deferred : hasDeferred p = true
  reported : p.root.done = done
  awaits : asynchronous p = done
  harness : usesComparison p = compare
  loaded : ∃ visited, Modules.Loads p.database [] [p.name] (.ready visited) ∧
    visited.length = files.length
  linked : Modules.Links p.database p.name .ready
  dependencies : Initial p w
  assertions : Follows p {world := w} p.root.steps result
  completed : quiet result.world = true

def Pass (done compare : Bool) (files : List File) : Prop :=
  ∃ p w result, Verified done compare files p w result

theorem sound {done compare files} (ok : check done compare files = true) :
    Pass done compare files := by
  unfold check at ok
  simp only [Id.run,pure] at ok
  split at ok
  next p decoded =>
    split at ok
    next visited load =>
      split at ok
      next w init =>
        split at ok
        next result trace =>
          simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨unique,⟨⟨⟨⟨decl,deferred⟩,report⟩,async⟩,harness⟩⟩,count⟩,link⟩,quiet⟩ := ok
          exact ⟨p,w,result,Read.decoded decoded,unique,decl,deferred,report,async,harness,
            ⟨visited,Modules.load_sound load,count⟩,Modules.link_sound link,
            initialized init,follows trace,quiet⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem Verified.no_early_entry {done compare files p w result}
    (h : Verified done compare files p w result) : quiet w = true := h.dependencies.idle

theorem reenter {p : Program} {w : World} {x : String}
    (started : w.started.contains x = true) (done : w.finished.contains x = true)
    (ready : quiet w = true) : activate p w x = some w := by
  have steps : walk p (fuel p) w [.visit x []] = some w := by
    have enough : 2 ≤ fuel p := by
      unfold fuel
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    generalize fuel p = n at *
    cases n with
    | zero => cases enough
    | succ n =>
      cases n with
      | zero => exact False.elim ((by decide : ¬ 2 ≤ 1) enough)
      | succ n =>
        rw [walk,shared_visit p started]
        rfl
  unfold activate
  rw [finished_ready done]
  change ((walk p (fuel p) w [.visit x []]) >>= fun u => do
    guard (quiet u && u.finished.contains x)
    return u) = some w
  rw [steps]
  change (guard ((quiet w && w.finished.contains x) = true) >>= fun _ => some w) = some w
  rw [ready,done]
  rfl

end JsProof.Test262.ModuleDeferredGraph
