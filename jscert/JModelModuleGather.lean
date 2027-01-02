import FlowLinear
import Test262ModuleAncestorsLaws

/-!
Expose each ancestor notification with its returned worklist. Reaching
the last pending dependency can add parents to the front of that list.
The machine may stop only after consuming the entire list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleGather
open Test262 Test262.ModuleAncestors
open Flow.Linear (machine)

variable {g : Graph} {s t : ModuleAncestors.State} {x : String} {xs rest : Names}

def signal (g : Graph) (x : String) (xs : Names) : Flow.Linear.Code ModuleAncestors.State Names :=
  .action (fun s => (notify g s x xs).map Prod.swap) "invalid module notification"

theorem signal_iff : Flow.Runs machine (signal g x xs) s rest t ↔ Notifies g s x xs t rest := by
  rw [signal,Flow.Runs.action_iff,← notify_iff]
  cases notify g s x xs with
  | none => simp
  | some p => obtain ⟨u,ys⟩ := p; simp [and_comm]

def gather (g : Graph) : Nat → Names → Flow.Linear.Code ModuleAncestors.State Unit
  | _,[] => .done ()
  | 0,_::_ => .blocked "pending ancestor notifications"
  | n+1,x :: xs => (signal g x xs).bind fun more => gather g n more

theorem finite {n} : Flow.Runs machine (gather g n xs) s () t ↔ collect g n s xs = some t := by
  induction n generalizing xs s with
  | zero =>
    cases xs with
    | nil => simp [gather,collect,Flow.Runs.done_iff]
    | cons => constructor <;> intro h <;> cases h
  | succ n ih =>
    cases xs with
    | nil => simp [gather,collect,Flow.Runs.done_iff]
    | cons x xs =>
      rw [gather,Flow.Runs.bind_iff,collect]
      constructor
      · rintro ⟨more,u,run,tail⟩
        rw [notify_iff.mpr (signal_iff.mp run)]
        exact ih.mp tail
      · intro h
        cases run : notify g s x xs with
        | none => rw [run] at h; cases h
        | some pair =>
          obtain ⟨u,more⟩ := pair
          rw [run] at h
          exact ⟨more,u,signal_iff.mpr (notify_iff.mp run),ih.mpr h⟩

def Completion (g : Graph) (s : ModuleAncestors.State) (xs : Names) (t : ModuleAncestors.State) :=
  ∃ n, Flow.Runs machine (gather g n xs) s () t

theorem completion_iff : Completion g s xs t ↔ Gathers g s xs t := by
  constructor
  · rintro ⟨_,h⟩; exact gathered (finite.mp h)
  · intro h
    induction h with
    | done => exact ⟨0,.done⟩
    | next head _ ih =>
      obtain ⟨n,run⟩ := ih
      exact ⟨n+1,Flow.Runs.bind_iff.mpr ⟨_,_,signal_iff.mpr head,run⟩⟩

theorem unique {u} (a : Completion g s xs t) (b : Completion g s xs u) : t = u :=
  (completion_iff.mp a).unique (completion_iff.mp b)

end JsProof.JSCert.Registered.ModuleGather
