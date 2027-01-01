import FlowAsyncDelegateHandler

/-! Characterize a scheduler run by the original FIFO judgment.
    Empty host and native queues are necessary at the end. Pending
    promises and rejected results remain separate observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

def Idle (s : Machine) := s.host = none ∧ s.tasks.queue = []

theorem turns_empty : turns s = [] ↔ Idle s := by
  rw [turns,Idle]
  cases s.host with
  | some _ => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | none =>
    cases s.tasks.queue with
    | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
    | cons => exact ⟨fun h => (by cases h),fun h => (by cases h.2)⟩

theorem at_head :
    ((∃ tail, turns s = x.turn :: tail) ∧ allowed x.turn (pop s) = true) ↔
      (match x.turn with
       | .host fn => s.host = some fn ∧ s.tasks.queue = []
       | .reaction job => s.host = none ∧ ∃ tail, s.tasks.queue = job :: tail) := by
  rcases x with ⟨turn,ops⟩
  dsimp only
  constructor
  · rintro ⟨⟨tail,eq⟩,ok⟩
    cases host : s.host with
    | some fn =>
      rw [turns,host] at eq
      cases eq
      rw [pop,host] at ok
      exact ⟨rfl,List.isEmpty_iff.mp ok⟩
    | none =>
      rw [turns,host] at eq
      cases queue : s.tasks.queue with
      | nil => rw [queue] at eq; cases eq
      | cons head jobs =>
        rw [queue] at eq
        cases eq
        exact ⟨rfl,_,rfl⟩
  · cases turn with
    | host fn =>
      rintro ⟨host,empty⟩
      rw [turns,pop,host]
      exact ⟨⟨_,rfl⟩,List.isEmpty_iff.mpr empty⟩
    | reaction job =>
      rintro ⟨host,tail,eq⟩
      rw [turns,host]
      dsimp only
      rw [eq]
      exact ⟨⟨_,rfl⟩,rfl⟩

theorem turn_iff :
    ((∃ tail, turns s = x.turn :: tail) ∧
      handle ⟨h,⟨none,pop s⟩,x :: xs⟩ x.turn = some w) ↔
      ∃ t, Moves s x t ∧ w = ⟨h,t,xs⟩ := by
  rw [one_turn,← and_assoc,at_head]
  constructor
  · rintro ⟨head,q,run,rfl⟩
    refine ⟨_,?_,rfl⟩
    rcases x with ⟨_ | _,ops⟩
    · obtain ⟨wait,empty⟩ := head
      rw [pop,wait] at run
      exact .host wait empty run
    · obtain ⟨pending,tail,fifo⟩ := head
      rw [pop,pending] at run
      dsimp only at run
      rw [fifo,List.tail_cons] at run
      exact .reaction pending fifo run
  · rintro ⟨_,move,rfl⟩
    cases move with
    | host wait empty run =>
      exact ⟨⟨wait,empty⟩,_,by rw [pop,wait]; exact run,rfl⟩
    | reaction pending fifo run =>
      refine ⟨⟨pending,_,fifo⟩,_,?_,rfl⟩
      rw [pop,pending]
      dsimp only
      rw [fifo,List.tail_cons]
      exact run

theorem fifo_iff :
    Reactions.Runs engine ⟨h,s,xs⟩ (xs.map Step.turn) ⟨h,t,[]⟩ ↔
      AsyncDelegate.Runs s xs t ∧ Idle t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro last
      cases last with
      | idle empty => exact ⟨.idle,turns_empty.mp empty⟩
    · rintro ⟨last,idle⟩
      cases last
      exact .idle (turns_empty.mpr idle)
  | cons x xs ih =>
    constructor
    · intro all
      cases all with
      | next first job rest =>
        obtain ⟨_,move,rfl⟩ := turn_iff.mp ⟨⟨_,first⟩,job⟩
        obtain ⟨later,idle⟩ := ih.mp rest
        exact ⟨.next move later,idle⟩
    · rintro ⟨all,idle⟩
      cases all with
      | next move rest =>
        obtain ⟨⟨_,first⟩,job⟩ := (turn_iff (h:=h) (xs:=xs)).mpr ⟨_,move,rfl⟩
        exact .next first job (ih.mpr ⟨rest,idle⟩)

def Drains (h : Store) (s : Machine) (xs : List Step) (t : Machine) :=
  Flow.VM.Trace expansion (Flow.VM.start scheduler.drain ⟨h,s,xs⟩)
    (Flow.VM.start (.done (xs.map Step.turn)) ⟨h,t,[]⟩)

theorem drains_iff :
    Drains h s xs t ↔ AsyncDelegate.Runs s xs t ∧ Idle t :=
  Flow.VM.execution_iff.trans (compatible.exact.trans fifo_iff)

theorem generic_iff :
    Drains h s xs t ↔ QueueComposition.Executes engine ⟨h,s,xs⟩ (xs.map Step.turn) ⟨h,t,[]⟩ :=
  compatible.equivalent

theorem drained_fifo (ran : Drains h s xs t) :
    ∃ added, xs.filterMap Step.job = s.tasks.queue ++ added ∧
      Async.Change s.tasks t.tasks added :=
  (drains_iff.mp ran).1.fifo (drains_iff.mp ran).2.2

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.turns_empty
#print axioms JsProof.Test262.AsyncDelegateComposition.at_head
#print axioms JsProof.Test262.AsyncDelegateComposition.turn_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.fifo_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.drains_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.generic_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.drained_fifo
