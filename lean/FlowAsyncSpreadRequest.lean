import FlowAsyncSpreadResume
import Test262AsyncSpreadRequest

/-!
The synchronous launch checks the declaration form, executes up to the
first suspension, queues requests, and emits one command per native
promise operation. A reply releases only the head request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Client := AsyncSpread.Program
abbrev Output := Data × List AsyncSpread.Op

variable {W : Type}

def enterPlan (scene : Scene) : Code W Output :=
  (build scene.literal.base scene.literal.parts).bind fun q =>
    let n := scene.inputs.length + 1
    .done ({pause := q,issued := scene.initial,pending := scene.initial,calls := 1},
      [.alloc] ++ awaited 1 0 q ++ allocate scene.initial.tail ++ subscriptions n (n+1) scene.bridge)

def start (p : Client) : Code W Output :=
  .read fun _ => fetch (AsyncDelegate.select p.form) fun selection =>
    insist (decide (selection = p.form.selection)) <|
      (enterPlan p.scene).bind fun out => insist (out.1.calls == p.count) (.done out)

theorem enter_eq (scene : Scene) (w : W) :
    effect (enterPlan scene) w = (enter scene).map (fun out => (out,w)) := by
  rw [enterPlan,Flow.Linear.sequence,build_eq,enter,beginBody]
  cases advance scene.literal.base scene.literal.parts <;> rfl

theorem start_eq (p : Client) (w : W) :
    effect (start p) w = (launch p).map (fun out => (out,w)) := by
  rw [start,effect,launch,AsyncDelegate.selected]
  dsimp only [fetch,Bind.bind,Option.bind]
  rw [show decide (p.form.selection = p.form.selection) = true from decide_eq_true rfl,
    AsyncEdge.allowed (Eq.refl p.form.selection)]
  change effect ((enterPlan p.scene).bind _) w = _
  rw [Flow.Linear.sequence,enter_eq]
  rcases enter p.scene with _|⟨d,ops⟩
  · rfl
  · dsimp only [Option.map,Bind.bind,Option.bind]
    cases d.calls == p.count <;> rfl

def continuePlan (fresh : Nat) (d : Data) (resolve : AsyncSpread.Op) : Code W Output :=
  match d.pending with
  | [] => .done (d,[resolve])
  | next :: _ => (resumePlan d.pause.frame next.argument).bind fun q =>
      .done ({d with pause := q},resolve :: awaited fresh next.id q)

theorem continue_eq (fresh : Nat) (d : Data) (resolve : AsyncSpread.Op) (w : W) :
    effect (continuePlan fresh d resolve) w =
      (continueQueued fresh d resolve).map (fun out => (out,w)) := by
  rw [continuePlan,continueQueued]
  cases d.pending with
  | nil => rfl
  | cons next rest =>
    dsimp only
    rw [Flow.Linear.sequence,resume_eq]
    cases resume d.pause.frame next.argument <;> rfl

def release (fresh : Nat) (d : Data) (id : Nat) (r : Async.Outcome) : Code W Output :=
  .read fun _ => match d.pending with
  | [] => .blocked "missing request"
  | current :: later =>
    let item : Reply := ⟨current.id,d.pause.value,false⟩
    insist (decide (current.id = id ∧ r = .fulfilled d.pause.value.value)) <|
      continuePlan fresh {d with pending := later,replied := d.replied ++ [item]}
        (.settle current.id (.fulfilled item.wrapper))

theorem release_eq (fresh : Nat) (d : Data) (id : Nat) (r : Async.Outcome) (w : W) :
    effect (release fresh d id r) w = (complete fresh d id r).map (fun out => (out,w)) := by
  rw [release,effect,complete]
  cases d.pending with
  | nil => rfl
  | cons current rest =>
    dsimp only
    by_cases matchHead : current.id = id ∧ r = .fulfilled d.pause.value.value
    · rw [show decide (current.id = id ∧ r = .fulfilled d.pause.value.value) = true from
        decide_eq_true matchHead,AsyncEdge.allowed matchHead]
      exact continue_eq fresh {d with pending := rest,replied :=
        d.replied ++ [⟨current.id,d.pause.value,false⟩]} (.settle current.id
          (.fulfilled (.object (8 + current.id)))) w
    · rw [show decide (current.id = id ∧ r = .fulfilled d.pause.value.value) = false from
        decide_eq_false matchHead,guard,ite_eq_right matchHead]
      rfl

end JsProof.Test262.AsyncSpreadComposition
