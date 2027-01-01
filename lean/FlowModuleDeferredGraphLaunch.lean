import FlowModuleDeferredGraphJobs

/-!
A synchronous dependency must have no unfinished child. An asynchronous
body with unfinished children joins the waiting list and issues no
promise commands until its final child completes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (Body)

def sync : Body → Code World Unit
  | .setup => .read fun w => .write {w with events := some []} (.done ())
  | .append v | .forward _ v | .publish _ _ (some v) => push v
  | .publish _ _ none => .done ()
  | .suspend .. => .blocked "asynchronous body"

theorem sync_eq (b w) :
    effect (sync b) w = (ModuleDeferredGraph.sync w b).map (Prod.mk ()) := by
  cases b with
  | setup | suspend => rfl
  | publish _ _ event =>
    cases event
    · rfl
    · exact push_eq _ _
  | _ => exact push_eq _ _

def launch (x : String) (children : List String) (b : Body) : Code World Unit :=
  .read fun w =>
    let pending := children.filter fun child => !w.finished.contains child
    match b with
    | .suspend first last =>
      if pending.isEmpty then suspend x first last else
        .write {w with waiting := w.waiting ++ [⟨x,pending,first,last⟩]} (.done ())
    | _ =>
      insist pending.isEmpty <|
        (sync b).bind fun _ => .read fun t => .write (t.finish x) (.done ())

theorem launch_eq (x children b w) : effect (launch x children b) w =
    (ModuleDeferredGraph.launch w x children b).map (Prod.mk ()) := by
  have syncRun : effect
      (insist (children.filter (fun child => !w.finished.contains child)).isEmpty
        ((sync b).bind fun _ => .read fun t => .write (t.finish x) (.done ()))) w =
      (do guard (children.filter (fun child => !w.finished.contains child)).isEmpty
          pure ((← ModuleDeferredGraph.sync w b).finish x)).map (Prod.mk ()) := by
    cases (children.filter (fun child => !w.finished.contains child)).isEmpty
    · rfl
    · change effect (Flow.Plan.bind (sync b) _) w =
        Option.map _ (Option.bind (ModuleDeferredGraph.sync w b) _)
      rw [Flow.Linear.sequence,sync_eq]
      cases ModuleDeferredGraph.sync w b <;> rfl
  cases b with
  | suspend first last =>
    rw [launch,effect,ModuleDeferredGraph.launch]
    dsimp only
    cases (children.filter (fun child => !w.finished.contains child)).isEmpty
    · rfl
    · rw [ite_eq_left rfl,suspend_eq,ite_eq_left rfl]
  | _ => exact syncRun

theorem delayed {w : World} {x first last} {cs : List String}
    (pending : (cs.filter fun child => !w.finished.contains child).isEmpty = false) :
    Runs machine (launch x cs (.suspend first last)) w ()
      {w with waiting := w.waiting ++ [⟨x,cs.filter (fun child => !w.finished.contains child),first,last⟩]} := by
  rw [launch,Flow.Runs.read_iff]
  dsimp only
  rw [pending]
  exact .write .done

end JsProof.Test262.ModuleDeferredGraphComposition
