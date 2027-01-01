import FlowModuleDeferredGraphSuspend

/-!
Resumption appends the remainder of the child body and settles its
capability. Only the separate completion job scans the saved parents.
A parent still missing a child stays in the waiting list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def release : List Parent → Code World Unit
  | [] => .done ()
  | m::ms => .read fun w =>
    if m.children.all w.finished.contains then
      (suspend m.name m.before m.after).bind fun _ => release ms
    else .write {w with waiting := w.waiting ++ [m]} (release ms)

theorem release_eq (ms w) :
    effect (release ms) w = (ModuleDeferredGraph.release w ms).map (Prod.mk ()) := by
  induction ms generalizing w with
  | nil => rfl
  | cons m ms ih =>
    rw [release,effect,ModuleDeferredGraph.release]
    cases m.children.all w.finished.contains with
    | false => exact ih _
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,Flow.Linear.sequence,suspend_eq]
      cases w.suspend _ _ _ with
      | none => rfl
      | some => exact ih _

def settle (x : String) (id : Nat) : Code World Unit :=
  .read fun t =>
    match t.promises.lookup id with
    | some (.pending [.complete name]) =>
      insist (name == x) <|
        (isolate t.promises (AsyncTaskComposition.apply (.settle id ended))).bind fun out =>
          .write {t with promises := out.2} (.done ())
    | _ => .blocked "missing module capability"

def advance : Reaction → Async.Outcome → Code World Unit
  | .resume x id last,out =>
    insist (decide (out = awaited)) <| (push last).bind fun _ => settle x id
  | .complete x,out =>
    insist (decide (out = ended)) <| .read fun w =>
      .write {w.finish x with waiting := []} (release w.waiting)

theorem advance_eq (job out w) :
    effect (advance job out) w = (ModuleDeferredGraph.advance w job out).map (Prod.mk ()) := by
  cases job with
  | complete x =>
    rw [advance,ModuleDeferredGraph.advance]
    cases decide (out = ended)
    · rfl
    · exact release_eq _ _
  | resume x id last =>
    rw [advance,ModuleDeferredGraph.advance]
    cases decide (out = awaited)
    · rfl
    · change effect (Flow.Plan.bind _ _) w = Option.map _ (Option.bind (w.push last) _)
      rw [Flow.Linear.sequence,push_eq]
      cases w.push last with
      | none => rfl
      | some t =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        rw [settle,effect]
        rcases t.promises.lookup id with _|⟨_|⟨op,_|⟨_,_⟩⟩⟩|⟨_⟩
        · rfl
        · rfl
        · cases op with
          | resume => rfl
          | complete name =>
            dsimp only
            cases name == x with
            | false => rfl
            | true =>
              change effect (Flow.Plan.bind _ _) t = _
              rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,AsyncTaskComposition.apply_eq,
                AsyncEdge.Op.apply]
              cases t.promises.settle id ended <;> rfl
        · cases op <;> rfl
        · rfl

end JsProof.Test262.ModuleDeferredGraphComposition
