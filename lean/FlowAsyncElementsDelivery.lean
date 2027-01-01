import FlowAsyncElementsLaunch

/-! Success requires the expected order, a single terminal notification,
    no queued jobs or unhandled rejections, and every allocated promise
    fulfilled. The VM also returns the full job trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job Return)
variable {s t : World} {gen : Bool} {sig : Signal} {r : Return}

def guardStep {A : Type} (b : Bool) (next : Code A) : Code A :=
  if b then next else .blocked "async class did not complete"

theorem guard_iff {A : Type} {b : Bool} {next : Code A} {x : A} :
    Runs vm (guardStep b next) s x t ↔ b = true ∧ Runs vm next s x t := by
  cases b with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩

def terminal (gen : Bool) (history : List Turn) : Code (List Turn) :=
  guardStep (history.map Prod.fst == AsyncElements.schedule gen) <|
    .read fun w => guardStep w.reported <| guardStep w.ledger.queue.isEmpty <|
      guardStep w.ledger.unhandled.isEmpty <|
        guardStep ((List.range w.ledger.fresh).all (AsyncElements.settled w.ledger)) <|
          .done history

theorem terminal_iff {history seen : List Turn} :
    Runs vm (terminal gen history) s seen t ↔
      history.map Prod.fst = AsyncElements.schedule gen ∧ s.complete = true ∧
        history = seen ∧ s = t := by
  rw [terminal,guard_iff,beq_iff_eq,Runs.read_iff,guard_iff,guard_iff,guard_iff,guard_iff,
    Runs.done_iff,AsyncElements.Queue.complete]
  simp only [Bool.and_eq_true,and_assoc]

def deliver (sig : Signal) (gen : Bool) (r : Return) : Code (List Turn) :=
  (launch gen r).bind fun _ => (scheduler sig).drain.bind (terminal gen)

theorem delivery_iff {last : Store} :
    (∃ history t, Runs vm (deliver sig gen r) s history t ∧ t.heap = last) ↔
      AsyncElements.Delivery sig.act gen r.value r.now r.whenReady last := by
  constructor
  · rintro ⟨history,t,run,heap⟩
    obtain ⟨⟨⟩,start,init,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨seen,w,jobs,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨order,ok,rfl,rfl⟩ := terminal_iff.mp done
    exact ⟨start,w,(launch_exact _ _).mp init,
      (queue_iff.mp ⟨_,jobs,order⟩).1,ok,heap⟩
  · rintro ⟨start,t,init,jobs,ok,heap⟩
    have clean := ok
    rw [AsyncElements.Queue.complete,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at clean
    obtain ⟨history,run,order⟩ := queue_iff.mpr ⟨jobs,List.isEmpty_iff.mp clean.1.1.2⟩
    exact ⟨history,t,Runs.bind_iff.mpr ⟨(),start,(launch_exact _ _).mpr init,
      Runs.bind_iff.mpr ⟨history,t,run,terminal_iff.mpr ⟨order,ok,rfl,rfl⟩⟩⟩,heap⟩

theorem delivered {history : List Turn} (ran : Runs vm (deliver sig gen r) s history t) :
    history.map Prod.fst = AsyncElements.schedule gen ∧ t.complete = true := by
  obtain ⟨_,_,_,rest⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,_,done⟩ := Runs.bind_iff.mp rest
  obtain ⟨order,ok,rfl,rfl⟩ := terminal_iff.mp done
  exact ⟨order,ok⟩

end JsProof.Test262.AsyncElementsComposition
