import FlowAsyncClassAllPerform

/-! Outer queue actions use their own capability table. A forwarded
    outcome settles the adopted promise before settling the subscriber.
    Only launch-time inspection can start the detached batch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncElements (Job undef)
abbrev Outside := AsyncElements.Queue Batch
abbrev Done (m : System) := Goes m
variable {m : System} {s : Machine} {k : Outside → Code Unit} {f : Outside → Option Machine}

def hold (q : Outside) (next : Code Unit) : Code Unit :=
  .read fun s => .write {s with outside := some q} next

theorem Goes.hold (q : Outside) {next : Code Unit} {out : Option Machine}
    (ok : Done m next {s with outside := some q} out) :
    Done m (hold q next) s out := Goes.read (Goes.write ok)

def deliverOuter (q : Outside) (k : Outside → Code Unit) : Code Unit := hold q (k q)

def outerTurn (q : Outside) (job : Job) (r : Async.Outcome) (k : Outside → Code Unit) :
    Code Unit :=
  let p := q.ledger
  match job with
  | .awaitReturn =>
    match r with
    | .fulfilled (.scalar x) =>
      demand (p.settle 0 (.fulfilled (.object 0))) fun ready =>
        deliverOuter {q with ledger := ready, heap := q.whenReady, iterator := some x} k
    | _ => .blocked "invalid generator value"
  | .inspect => .blocked "inspection has already run"
  | .thenable =>
    match r with
    | .fulfilled (.promise id) =>
      hold {q with ledger := p.alloc} <|
        demand (p.alloc.subscribe id .forward) fun next =>
          deliverOuter {q with ledger := next} k
    | _ => .blocked "expected adopted promise"
  | .forward =>
    demand (p.settle 1 r) fun sent =>
      hold {q with ledger := sent} <|
        demand (sent.settle (p.fresh - 1) undef) fun ready =>
          deliverOuter {q with ledger := ready} k
  | .report =>
    match r with
    | .fulfilled (.scalar .undef) =>
      check (!q.reported) <|
        demand (p.settle 2 undef) fun sent =>
          deliverOuter {q with ledger := sent, reported := true} k
    | _ => .blocked "outer host notification failed"

def quiet (_ : Datum) (_ : Batch) : Option Batch := none

theorem Goes.outerTurn (q : Outside) (job : Job) (r : Async.Outcome)
    (ok : ∀ t, Done m (k t) {s with outside := some t} (f t)) :
    Done m (outerTurn q job r k) s (AsyncElements.consume quiet q job r >>= f) := by
  cases job with
  | awaitReturn =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v =>
      cases v <;> try exact Goes.blocked
      rw [AsyncElements.consume,nested]
      apply Goes.demand
      intro p
      exact Goes.hold _ (ok _)
  | inspect =>
    rw [AsyncElements.consume]
    cases AsyncElements.operand q.iterator r <;> exact Goes.blocked
  | thenable =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v =>
      cases v <;> try exact Goes.blocked
      rw [AsyncElements.consume,nested]
      apply Goes.hold
      apply Goes.demand
      intro p
      apply Goes.hold
      exact ok _
  | forward =>
    rw [AsyncElements.consume,nested]
    apply Goes.demand
    intro p
    rw [nested]
    apply Goes.hold
    apply Goes.demand
    intro t
    apply Goes.hold
    exact ok _
  | report =>
    cases r with
    | rejected => exact Goes.blocked
    | fulfilled v =>
      cases v <;> try exact Goes.blocked
      rename_i x
      cases x <;> try exact Goes.blocked
      rw [AsyncElements.consume,nested]
      apply Goes.check
      rw [nested]
      apply Goes.demand
      intro p
      exact Goes.hold _ (ok _)

def advanceOuter (q : Outside) (job : Job) (k : Outside → Code Unit) : Code Unit :=
  match q.ledger.queue with
  | [] => .blocked "missing outer reaction"
  | (label,r)::rest =>
    let next := {q with ledger := {q.ledger with queue := rest}}
    check (label == job) <| hold next (outerTurn next label r k)

theorem Goes.advanceOuter (q : Outside) (job : Job)
    (ok : ∀ t, Done m (k t) {s with outside := some t} (f t)) :
    Done m (advanceOuter q job k) s (AsyncElements.advance quiet q job >>= f) := by
  rw [AsyncClassAllComposition.advanceOuter,AsyncElements.advance]
  cases q.ledger.queue with
  | nil => exact Goes.blocked
  | cons task rest =>
    obtain ⟨label,r⟩ := task
    dsimp only
    rw [nested]
    apply Goes.check
    apply Goes.hold
    apply Goes.outerTurn
    exact ok

end JsProof.Test262.AsyncClassAllComposition
