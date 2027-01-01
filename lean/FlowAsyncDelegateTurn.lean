import FlowAsyncDelegateResume

/-! Remove the expected queue head before touching the object store.
    The subsequent promise commands are computed from the actual return
    value. The result of a host then-call becomes the input to resume. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {A : Type} {cs : List Command}

def turn (j : Turn) (body : Code A) (after : A → List Command) : Code A :=
  .read fun state =>
    match takeTurn state.machine ⟨j,[]⟩ with
    | none => .blocked "missing suspension or wrong job"
    | some tasks =>
      .write {state with machine := ⟨none,tasks⟩}
        (body.bind fun value => (issue (after value)).bind fun _ => .done value)

theorem move_iff :
    Moves s ⟨j,cs⟩ t ↔ ∃ q, takeTurn s ⟨j,[]⟩ = some q ∧
      ∃ r, AsyncEdge.issue q cs = some r ∧ t = ⟨none,r⟩ := by
  rw [← step_iff,step]
  constructor
  · intro ok
    obtain ⟨_,found,rest⟩ := AsyncEdge.bind_some ok
    obtain ⟨_,run,done⟩ := AsyncEdge.bind_some rest
    cases done
    exact ⟨_,found,_,run,rfl⟩
  · rintro ⟨q,head,r,run,rfl⟩
    have hit : takeTurn s ⟨j,cs⟩ = some q := head
    rw [hit]
    dsimp only [Bind.bind,Option.bind]
    rw [run]
    rfl

theorem turn_iff_live {body : Code A} {f : Effect A} (model : Models sys body f)
    {after : A → List Command} {a : A} :
    Flow.Runs sys (turn j body after) ⟨h,s,xs⟩ a w ↔
      ∃ g t, f h = some (a,g) ∧ Moves s ⟨j,after a⟩ t ∧ w = ⟨g,t,xs⟩ := by
  rw [turn,Flow.Runs.read_iff]
  dsimp only
  constructor
  · intro run
    cases head : takeTurn s ⟨j,[]⟩ with
    | none => rw [head] at run; cases run
    | some tasks =>
      rw [head,Flow.Runs.write_iff,Flow.Runs.bind_iff] at run
      obtain ⟨out,_,first,rest⟩ := run
      obtain ⟨heap,ok,rfl⟩ := model.mp first
      obtain ⟨⟨⟩,_,commands,last⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨next,done,rfl⟩ := issue_iff.mp commands
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp last
      exact ⟨_,_,ok,move_iff.mpr ⟨tasks,head,next,done,rfl⟩,rfl⟩
  · rintro ⟨g,t,ok,move,rfl⟩
    obtain ⟨tasks,head,next,done,rfl⟩ := move_iff.mp move
    rw [head,Flow.Runs.write_iff,Flow.Runs.bind_iff]
    exact ⟨a,_,model.mpr ⟨g,ok,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(),_,issue_iff.mpr ⟨next,done,rfl⟩,.done⟩⟩

def host (q : Setup) (fn : Nat) :=
  turn (.host fn) (deferred q fn) fun ready => [.settle 1 ready.outcome]

def wakeup (q : Setup) (r : Ready) (d : Delay) : Code Process :=
  .read fun before =>
    (turn (.reaction (.resume,r.outcome)) (continueAt q r)
        (fun a => [.settle 0 a.outcome])).bind fun answer =>
      .read fun after => .done ⟨d,before.heap,answer,after.heap⟩

theorem wakeup_iff {r : Ready} {d : Delay} {proc : Process} {q : Setup} :
    Flow.Runs sys (wakeup q r d) ⟨h,s,xs⟩ proc w ↔
      ∃ a g t, resume q h r = some (a,g) ∧ Moves s (wake a r) t ∧
        proc = ⟨d,h,a,g⟩ ∧ w = ⟨g,t,xs⟩ := by
  rw [wakeup,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,_,run,done⟩
    obtain ⟨_,_,ready,move,rfl⟩ := (turn_iff_live (resume_exact q r)).mp run
    rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at done
    exact ⟨_,_,_,ready,move,done.1.symm,done.2.symm⟩
  · rintro ⟨a,g,t,ready,move,rfl,rfl⟩
    exact ⟨a,_,(turn_iff_live (resume_exact q r)).mpr ⟨g,t,ready,move,rfl⟩,.read .done⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.move_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.turn_iff_live
#print axioms JsProof.Test262.AsyncDelegateComposition.wakeup_iff
