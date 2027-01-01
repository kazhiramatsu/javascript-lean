import FlowAsyncGenPromise

/-! Reserve the adapter result before the unwrap job, then subscribe to
    the adapter. Delegation installs a separate receive reaction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def adapterPull (via : Option Nat) : Action :=
  .read fun w => require (w.phase = .executing) <|
    let item := w.remaining.head?
    let (v,t) := w.wrap item
    let u := {(t.push (.pull item.isNone)) with remaining := w.remaining.tail}
    let adapter := u.tasks.fresh
    let wrapper := adapter + 1
    let r := u.nextObject
    let k := match via with
      | none => Tag.resume r item
      | some dest => Tag.delegate r item dest
    .write u <| allocate <| allocate <|
      follow (settle wrapper (.fulfilled v)) <|
        .read fun a => .write {a with nextObject := r+1} <|
          follow (subscribe wrapper (.unwrap adapter v r item.isNone)) (subscribe adapter k)

theorem adapter_exact (via : Option Nat) :
    Exact (adapterPull via) s (s.adapterPull via) := by
  apply Exact.read
  unfold World.adapterPull
  apply Exact.require
  apply Exact.write
  apply allocate_exact
  apply allocate_exact
  apply Exact.follow (settle_exact _ _)
  intro a
  apply Exact.read
  apply Exact.write
  exact Exact.follow (subscribe_exact _ _) fun _ => subscribe_exact _ _

def pull : Action :=
  .read fun w =>
    match w.stream with
    | .direct => adapterPull none
    | .suspendedStart | .suspendedYield =>
      let dest := w.tasks.fresh
      allocate <| .read fun t =>
        .write {(t.push .delegateNext) with stream := .executing} <|
          follow (adapterPull (some dest)) (subscribe dest (.receive w.remaining.head?))
    | _ => .blocked "delegate is not suspended"

theorem pull_exact : Exact pull s s.pull := by
  rw [pull,World.pull]
  apply Exact.read
  cases s.stream
  · exact adapter_exact _
  · exact allocate_exact (Exact.read (Exact.write
      (Exact.follow (adapter_exact _) fun _ => subscribe_exact _ _)))
  · exact Exact.blocked
  · exact allocate_exact (Exact.read (Exact.write
      (Exact.follow (adapter_exact _) fun _ => subscribe_exact _ _)))
  all_goals exact Exact.blocked

def publish (dest : Nat) (r : IteratorResult) : Action :=
  .read fun w => require (w.stream = .executing) <|
    let next := if r.done then Stream.completed else .suspendedYield
    .write {(w.push (.publish r.done)) with stream := next} <|
      result r.value r.done (settle dest (.fulfilled (.object w.nextObject)))

theorem publish_exact (dest : Nat) (r : IteratorResult) :
    Exact (publish dest r) s (s.publish dest r) := by
  apply Exact.read
  unfold World.publish
  apply Exact.require
  apply Exact.write
  exact result_exact (settle_exact _ _)

end JsProof.Test262.AsyncGenComposition
