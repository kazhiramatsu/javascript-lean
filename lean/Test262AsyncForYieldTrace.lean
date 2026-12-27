import Test262AsyncForYieldOrder

set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Reactions
open Async (bind_some)
open AsyncForWrite (Input guard_true)

variable {strict : Bool} {p : Program} {x : Input} {id : Nat} {a b : Phase}
  {ops : List Op} {s t : World} {j : Job} {jobs : List Job}

theorem advanced (h : dispatch strict p x id a j = some (b,ops)) :
    Progress strict p x a b (marks j) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | unwrap | caught =>
    cases a <;> dsimp only [dispatch] at h
    all_goals
      obtain ⟨_,_,known⟩ := bind_some h
      cases known
      exact fun inv => ⟨inv,(List.append_nil _).symm⟩
  | resume adapter item =>
    cases item with
    | true =>
      cases a <;> try cases h
      dsimp only [dispatch] at h
      obtain ⟨_,_,entry⟩ := bind_some h
      exact entered entry
    | false =>
      cases a <;> try cases h
      · rename_i head
        dsimp only [dispatch] at h
        obtain ⟨_,guarded,known⟩ := bind_some h
        cases known
        refine fun prior => ⟨prior,?_⟩
        change head.path = _
        rw [First.path,(guard_true guarded).1]
        rfl
      · rename_i last
        dsimp only [dispatch] at h
        obtain ⟨_,guarded,known⟩ := bind_some h
        cases known
        refine fun prior => ⟨prior,?_⟩
        change last.path p = _
        rw [Last.path,(guard_true guarded).1]
        rfl
  | publish =>
    cases a <;> try cases h
    rename_i head
    dsimp only [dispatch] at h
    obtain ⟨_,guarded,known⟩ := bind_some h
    cases known
    refine fun prior => ⟨prior,?_⟩
    change head.path = _
    rw [First.path,(guard_true guarded).1]
    rfl
  | first =>
    cases a <;> try cases h
    dsimp only [dispatch] at h
    obtain ⟨_,guarded,called⟩ := bind_some h
    rw [guard_true guarded]
    exact requested called
  | returning =>
    cases a <;> try cases h
    dsimp only [dispatch] at h
    obtain ⟨_,_,later⟩ := bind_some h
    exact left later
  | closed =>
    cases a <;> try cases h
    rename_i last
    dsimp only [dispatch] at h
    obtain ⟨_,guarded,known⟩ := bind_some h
    cases known
    refine fun prior => ⟨prior,?_⟩
    change last.path p = _
    rw [Last.path,(guard_true guarded).1]
    rfl
  | second =>
    cases a <;> try cases h
    rename_i last
    dsimp only [dispatch] at h
    obtain ⟨_,guarded,observe⟩ := bind_some h
    obtain ⟨obs,seen,known⟩ := bind_some observe
    cases known
    have eq := (inspected seen).1
    subst last
    rw [guard_true guarded]
    exact fun prior => ⟨⟨prior,seen⟩,rfl⟩
  | done =>
    cases a <;> try cases h
    dsimp only [dispatch] at h
    obtain ⟨_,_,known⟩ := bind_some h
    cases known
    exact fun prior => ⟨prior,rfl⟩

theorem handled (h : handle strict p s j = some t) :
    t.input = s.input ∧ Async.Local s.tasks t.tasks ∧
    Progress strict p s.input s.phase t.phase (marks j) := by
  unfold handle at h
  obtain ⟨⟨ph,commands⟩,sent,h⟩ := bind_some h
  obtain ⟨_,added,h⟩ := bind_some h
  cases h
  exact ⟨rfl,issued added,advanced sent⟩

theorem followed (run : Runs (engine strict p) s jobs t)
    (origin : s.input = x) (ok : Enabled strict p x s.phase) :
    t.input = x ∧ Enabled strict p x t.phase ∧
    t.phase.path p = s.phase.path p ++ jobs.flatMap marks := by
  induction run with
  | idle => exact ⟨origin,ok,(List.append_nil _).symm⟩
  | @next w v u j js history _ send _ ih =>
    obtain ⟨input,_,step⟩ := handled (s := pop w) (j := j) send
    have eq : (pop w).input = x := origin
    rw [eq] at step
    obtain ⟨more,delta⟩ := step ok
    obtain ⟨last,holds,trace⟩ := ih (input.trans eq) more
    refine ⟨last,holds,?_⟩
    rw [trace,delta,List.append_assoc,List.flatMap_cons]
    rfl

theorem queue (run : Runs (engine strict p) s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history (fun w => w.tasks) (fun _ => rfl) _ run
  intro w v job js pending step
  have before : (pop w).tasks = {w.tasks with queue := js} := by
    change {w.tasks with queue := w.tasks.queue.tail} = _
    change w.tasks.queue = _ at pending
    rw [pending]
    rfl
  rw [← before]
  exact (handled (s := pop w) (j := job) step).2.1

end JsProof.Test262.AsyncForYield
