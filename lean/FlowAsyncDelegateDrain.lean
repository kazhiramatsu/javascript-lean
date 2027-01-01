import FlowAsyncDelegateObserver

/-! Idleness alone does not guarantee that the observer ran. Check
    that the full handler script was consumed and recover the actual
    sequence of turns from an arbitrary successful scheduler result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {c : Client} {last : Machine}

variable {history : List Turn}

theorem chosen {q : Tasks} (ran : handle ⟨h,⟨none,q⟩,x::xs⟩ j = some w) :
    x.turn = j := by
  rw [handle] at ran
  dsimp only at ran
  split at ran
  next ok => exact ok.1
  next => cases ran

theorem consumed (ran : Reactions.Runs engine ⟨h,s,xs⟩ history w)
    (finished : w.pending = []) : history = xs.map Step.turn ∧ w.heap = h := by
  induction xs generalizing s history with
  | nil =>
    cases ran with
    | idle => exact ⟨rfl,rfl⟩
    | next _ bad _ => cases bad
  | cons x xs ih =>
    cases ran with
    | idle => cases finished
    | next first job rest =>
      cases chosen job
      obtain ⟨_,move,rfl⟩ := turn_iff.mp ⟨⟨_,first⟩,job⟩
      obtain ⟨eq,heap⟩ := ih rest
      exact ⟨congrArg (List.cons _) eq,heap⟩

theorem drain_complete :
    (Flow.Runs (Flow.plain expansion) scheduler.drain ⟨h,s,xs⟩ history w ∧
      w.pending = []) ↔
    history = xs.map Step.turn ∧ w = ⟨h,w.machine,[]⟩ ∧ AsyncDelegate.Runs s xs w.machine ∧
      Idle w.machine := by
  rw [compatible.exact]
  obtain ⟨heap,control,pending⟩ := w
  dsimp only
  constructor
  · rintro ⟨ran,rfl⟩
    obtain ⟨rfl,rfl⟩ := consumed ran rfl
    exact ⟨rfl,rfl,fifo_iff.mp ran⟩
  · rintro ⟨rfl,eq,rest⟩
    cases eq
    exact ⟨fifo_iff.mpr rest,rfl⟩

def conclude (c : Client) (seen : List Turn) : Code (Client × List Turn) :=
  .read fun state =>
    if state.pending.isEmpty then
      if clean state.machine ∧ seen.filterMap report = [Async.undef] then .done (c,seen)
      else .blocked "unclean delegate completion"
    else .blocked "unconsumed delegate handlers"

theorem conclude_iff {v : World} {answer : Client × List Turn} :
    Flow.Runs sys (conclude c history) v answer w ↔
      v.pending = [] ∧ clean v.machine ∧ history.filterMap report = [Async.undef] ∧
      answer = (c,history) ∧ w = v := by
  rw [conclude,Flow.Runs.read_iff]
  split
  next empty =>
    split
    next ok =>
      rw [Flow.Runs.done_iff]
      exact ⟨fun h => ⟨List.isEmpty_iff.mp empty,ok.1,ok.2,h.1.symm,h.2.symm⟩,
        fun ⟨_,_,_,a,b⟩ => ⟨a.symm,b.symm⟩⟩
    next bad =>
      exact ⟨fun h => (by cases h),fun ⟨_,a,b,_⟩ => False.elim (bad ⟨a,b⟩)⟩
  next bad =>
    exact ⟨fun h => (by cases h),fun h => False.elim (bad (List.isEmpty_iff.mpr h.1))⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.chosen
#print axioms JsProof.Test262.AsyncDelegateComposition.consumed
#print axioms JsProof.Test262.AsyncDelegateComposition.drain_complete
#print axioms JsProof.Test262.AsyncDelegateComposition.conclude_iff
