import FlowAsyncSpreadRequest
import Test262AsyncSpreadReactionRules

/-!
A handoff enters another request before the current reaction settles.
A failed assertion stops evaluation of later assertions and rejects the
child. A fulfillment skips a catch-only callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)
variable {W : Type}

def handoffPlan (fresh : Nat) (d : Data) (dest : Nat) (r : Async.Outcome) : Code W Output :=
  .read fun _ => fetch (delivered d r) fun previous =>
    insist d.pending.isEmpty <|
      (resumePlan d.pause.frame previous.value).bind fun q =>
        let next : Request := ⟨fresh,previous.value⟩
        .done ({d with pause := q,issued := d.issued ++ [next],pending := [next]},
          [.alloc] ++ awaited (fresh+1) fresh q ++ subscriptions fresh (fresh+2) false ++
            [.settle dest Async.unitResult])

theorem handoff_eq (fresh : Nat) (d : Data) (dest : Nat) (r : Async.Outcome) (w : W) :
    effect (handoffPlan fresh d dest r) w =
      (handoff fresh d dest r).map (fun out => (out,w)) := by
  rw [handoffPlan,effect,handoff]
  rcases delivered d r with _|prev
  · rfl
  · dsimp only [fetch,Bind.bind,Option.bind]
    cases d.pending.isEmpty with
    | false => rfl
    | true =>
      change effect ((resumePlan d.pause.frame prev.value).bind _) w = _
      rw [Flow.Linear.sequence,resume_eq]
      dsimp only [guard,ite_true,Bind.bind,Option.bind,Pure.pure]
      cases resume d.pause.frame prev.value <;> rfl

def tests (scene : Scene) (item : Reply) : List Test → Code W Bool
  | [] => .done true
  | t :: ts => .read fun _ => fetch (test scene item t) fun ok =>
      if ok then tests scene item ts else .done false

theorem tests_eq (scene : Scene) (item : Reply) (xs : List Test) (w : W) :
    effect (tests scene item xs) w = (checkAll scene item xs).map (fun b => (b,w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tests,effect,checkAll]
    rcases test scene item x with _|(_|_)
    · rfl
    · rfl
    · exact ih

theorem tested {scene : Scene} {item : Reply} {xs : List Test} {b : Bool} {s : W} :
    Runs machine (tests scene item xs) s b s ↔ Tests scene item xs b := by
  rw [Flow.Linear.runs_iff,tests_eq,← tests_iff]
  cases checkAll scene item xs with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

def inspect (p : Client) (d : Data) (dest : Nat) (r : Async.Outcome) : Code W Output :=
  .read fun _ => fetch (delivered d r) fun item =>
    (tests p.scene item p.tests).bind fun ok =>
      let out := if ok then Async.unitResult else Async.Outcome.rejected (.testError 0)
      .done ({d with tested := some ok},[.settle dest out])

theorem inspect_eq (p : Client) (d : Data) (dest : Nat) (r : Async.Outcome) (w : W) :
    effect (inspect p d dest r) w = (checkReply p d dest r).map (fun out => (out,w)) := by
  rw [inspect,effect,checkReply]
  rcases delivered d r with _|reply
  · rfl
  · dsimp only [fetch,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,tests_eq]
    cases checkAll p.scene reply p.tests <;> rfl

def reaction (p : Client) (fresh : Nat) (d : Data) : Job → Code W Output
  | (.warm id,r) => release fresh d id r
  | (.handoff dest,r) => handoffPlan fresh d dest r
  | (.check dest,r) => inspect p d dest r
  | (.recover dest,r) => fetch (catchOnly d dest r) .done
  | (.done dest,r) => fetch (notify d dest r) .done

theorem reaction_eq (p : Client) (fresh : Nat) (d : Data) (j : Job) (w : W) :
    effect (reaction p fresh d j) w = (dispatch p fresh d j).map (fun out => (out,w)) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | warm => exact release_eq _ _ _ _ _
  | handoff => exact handoff_eq _ _ _ _ _
  | check => exact inspect_eq _ _ _ _ _
  | recover | done => cases r <;> rfl

theorem reaction_iff {p : Client} {d t : Data} {j : Job} {fresh : Nat} {w : W}
    {ops : List AsyncSpread.Op} :
    Runs machine (reaction p fresh d j) w (t,ops) w ↔ Reaction p fresh d j t ops := by
  rw [Flow.Linear.runs_iff,reaction_eq,← AsyncSpread.reaction_iff]
  cases dispatch p fresh d j with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.AsyncSpreadComposition
