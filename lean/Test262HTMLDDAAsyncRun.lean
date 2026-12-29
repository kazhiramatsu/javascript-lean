import Test262HTMLDDAAsyncError

/-! PerformPromiseThen on a rejected promise schedules a reaction and
clears the pending notification. The subsequent then observes a pending
promise. Precisely one call to $DONE follows a successful assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAAsync
open Values (Text)
open Objects

def caught : Jobs := {failure.alloc with queue := [(.report,errorResult)],unhandled := []}
def waiting := caught.alloc.put 1 (.pending [.done])
def shift (s : Jobs) : Jobs := {s with queue := s.queue.tail}
def reported := (shift waiting).notify 1 [.done] undefined
def finalState := (shift reported).notify 2 [] undefined

def Scheduled : Prop :=
  failure.alloc.subscribe 0 .report = some caught ∧
  caught.alloc.subscribe 1 .done = some waiting ∧
  waiting.lookup 1 = some (.pending [.done]) ∧
  waiting.queue = [(.report,errorResult)] ∧ waiting.unhandled = []

theorem attached : Scheduled := ⟨rfl,rfl,rfl,rfl,rfl⟩

def report (p : Program) (msg : Text) (s : Jobs) : Option Jobs := do
  let (.report,.rejected (.object i))::_ := s.queue | none
  guard (i = errorId)
  let ok ← test p msg
  (shift s).settle 1 (if ok then undefined else .rejected (.testError 0))

theorem consumes {p msg} (native : NativeMessage msg) (short : Prompt p) :
    report p msg waiting =
      (shift waiting).settle 1 (if p.typeError then undefined else .rejected (.testError 0)) := by
  unfold report
  change (test p msg >>= fun ok => (shift waiting).settle 1
    (if ok then undefined else .rejected (.testError 0))) = _
  rw [comparison native short]
  rfl

def finish (s : Jobs) : Option (Jobs × List Async.Value) := do
  let (.done,out)::_ := s.queue | none
  let argument := match out with
    | .fulfilled v | .rejected v => v
  let t ← (shift s).settle 2 undefined
  return (t,[argument])

def Finished : Prop :=
  reported.queue = [(.done,undefined)] ∧
  finish reported = some (finalState,[.scalar .undef]) ∧
  finalState.queue = [] ∧ finalState.unhandled = [] ∧
  finalState.lookup 0 = some (.settled errorResult) ∧
  finalState.lookup 1 = some (.settled undefined) ∧
  finalState.lookup 2 = some (.settled undefined)

theorem completed : Finished := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def check (p : Program) :=
  decide (p.width + 11 ≤ 1024) &&
  match start with
  | some (.typeError,_) => (test p []).getD false
  | _ => false

theorem accepted_iff (p : Program) :
    check p = true ↔ Prompt p ∧ p.typeError = true := by
  change (decide (p.width + 11 ≤ 1024) && (test p []).getD false) = true ↔ _
  rw [Bool.and_eq_true_iff]
  have h : NativeMessage [] := by unfold NativeMessage; decide
  constructor
  · rintro ⟨short,ok⟩
    have bound := of_decide_eq_true short
    rw [comparison h bound] at ok
    exact ⟨bound,ok⟩
  · rintro ⟨bound,ok⟩
    refine ⟨decide_eq_true bound,?_⟩
    rw [comparison h bound]
    exact ok

def Verified (p : Program) : Prop :=
  Acquisition ∧ idle.alloc.settle 0 errorResult = some failure ∧
  failure.unhandled = [0] ∧ Scheduled ∧
  ∀ msg, NativeMessage msg →
    projected msg "constructor" (.object typeCtor) ∧
    projected msg "name" (.primitive (.text nativeName)) ∧
    projected msg "message" (.primitive (.text msg)) ∧
    p.width + (rendered msg).length ≤ 9007199254740991 ∧
    test p msg = some true ∧ report p msg waiting = some reported ∧ Finished

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨bound,eq⟩ := (accepted_iff p).mp ok
  refine ⟨acquire_failed,rejected_early.2.1,rejected_early.2.2.2.1,attached,?_⟩
  intro msg native
  obtain ⟨_,ctor,name,message,_⟩ := fields msg
  refine ⟨ctor,name,message,room native bound,?_,?_,completed⟩
  · rw [comparison native bound,eq]
  · rw [consumes native bound,eq]
    rfl

end JsProof.Test262.HTMLDDAAsync
