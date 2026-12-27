import Test262AsyncElementsQueue

/-!
For an arbitrary heap and partial callback, the exact FIFO trace exists
precisely when that callback returns normally with the observed final heap.
In particular a missing handler, a failed assertion and an unfinished
program are not silently treated as a successful $DONE notification.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values
variable {A : Type}

private theorem unbind {B C : Type} {m : Option B} {f : B → Option C} {v : C}
    (ok : (m >>= f) = some v) : ∃ b, m = some b ∧ f b = some v := by
  cases m with
  | none => cases ok
  | some b => exact ⟨b,rfl,ok⟩

theorem publish_iff (act : Datum → A → Option A) (gen : Bool) (x : Datum) (h ready final : A) :
    publish act gen x h ready = some final ↔ Delivery act gen x h ready final := by
  unfold publish
  constructor
  · intro ok
    obtain ⟨start,startup,ok⟩ := unbind ok
    obtain ⟨finish,run,ok⟩ := unbind ok
    refine ⟨start,finish,startup,(drain_iff _ _ _ _).mp run,?_⟩
    cases clean : finish.complete with
    | false => rw [clean] at ok; cases ok
    | true =>
      rw [clean] at ok
      exact ⟨rfl,Option.some.inj ok⟩
  · rintro ⟨start,finish,startup,run,clean,rfl⟩
    have done := (drain_iff _ _ _ _).mpr run
    simp only [startup,Option.bind_eq_bind,Option.bind_some,done,clean]
    rfl

private def callbackState (gen : Bool) (x : Datum) (h ready : A) : Queue A :=
  let s := (launch gen x h ready).getD ⟨{},h,ready,none,false⟩
  let ready := if gen then (advance (fun _ _ => none) s .awaitReturn).getD s else s
  { ready with ledger := { ready.ledger with queue := [] } }

private def afterCallback (act : Datum → A → Option A) (s : Queue A) (value : Option A) :
    Option A := do
  let finish ← (value >>= beginAdoption s) >>= fun next =>
    drain act next [.thenable,.forward,.report]
  guard finish.complete
  return finish.heap

set_option maxHeartbeats 800000 in
theorem publish_exact (act : Datum → A → Option A) (gen : Bool) (x : Datum) (h ready : A) :
    publish act gen x h ready = act x (if gen then ready else h) := by
  have split : publish act gen x h ready = afterCallback act (callbackState gen x h ready) (act x (if gen then ready else h)) := by
    cases gen <;> rfl
  rw [split]
  cases value : act x (if gen then ready else h) <;> cases gen <;> rfl

theorem delivery_iff (act : Datum → A → Option A) (gen : Bool) (x : Datum) (h ready final : A) :
    Delivery act gen x h ready final ↔ act x (if gen then ready else h) = some final := by
  rw [← publish_iff,publish_exact]

theorem Delivery.deterministic {act : Datum → A → Option A} {gen : Bool} {x : Datum}
    {h ready final other : A} (run : Delivery act gen x h ready final) (alt : Delivery act gen x h ready other) :
    final = other :=
  Option.some.inj (((delivery_iff _ _ _ _ _ _).mp run).symm.trans ((delivery_iff _ _ _ _ _ _).mp alt))

theorem Delivery.quiescent {act : Datum → A → Option A} {gen : Bool} {x : Datum}
    {h ready final : A} (run : Delivery act gen x h ready final) :
    ∃ start finish, launch gen x h ready = some start ∧ Runs act start (schedule gen) finish ∧
      finish.reported = true ∧ finish.ledger.queue = [] ∧ finish.ledger.unhandled = [] ∧
      (List.range finish.ledger.fresh).all (settled finish.ledger) = true ∧
      finish.heap = final := by
  obtain ⟨start,finish,init,trace,done,store⟩ := run
  simp only [Queue.complete,Bool.and_eq_true,List.isEmpty_iff] at done
  exact ⟨start,finish,init,trace,done.1.1.1,done.1.1.2,done.1.2,done.2,store⟩

end JsProof.Test262.AsyncElements
