import FlowPromiseBarrierCommand

/-!
Separate exhaustion from a returned combinator. Releasing the sentinel
may itself invoke user code before the method returns. A late callback
instead sees the store after that return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBarrierComposition
open PromiseBarrier
open Flow.Linear (effect machine expansion fetch insist store store_then store_bind store_iff)

def adjust (f : File) (c : Change) : Code Unit :=
  if f.method.aggregate then (trigger f c).bind fun _ => .done () else .done ()

theorem adjust_eq (f : File) (c : Change) (w : World) :
    store (adjust f c) w = w.adjust f c := by
  rw [adjust,World.adjust]
  cases f.method.aggregate with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,store_bind,trigger_eq,World.change]
    cases w.trigger f c <;> rfl

def log (e : Event) : Code Unit :=
  .read fun w => .write (w.log e) (.done ())

def pull (f : File) : Code Unit :=
  .read fun w =>
    (log (.next w.cursor)).bind fun _ =>
      (log (.identity w.cursor)).bind fun _ =>
        (adjust f .reserve).bind fun _ =>
          (log (.thenCall w.cursor)).bind fun _ =>
            .read fun t => .write {t with localIndex := some w.cursor, cursor := w.cursor+1}
              (.done ())

theorem pull_eq (f : File) (w : World) : store (pull f) w = w.pull f := by
  let ready := (w.log (.next w.cursor)).log (.identity w.cursor)
  change store ((adjust f .reserve).bind fun _ =>
    (log (.thenCall w.cursor)).bind fun _ =>
      .read fun t => .write {t with localIndex := some w.cursor, cursor := w.cursor+1}
        (.done ())) ready = _
  rw [store_then,adjust_eq,World.pull]
  change _ = (ready.adjust f .reserve >>= fun t => some
    {t.log (.thenCall w.cursor) with localIndex := some w.cursor, cursor := w.cursor + 1})
  cases ready.adjust f .reserve <;> rfl

def exitLoop (f : File) : Code Unit :=
  (log .done).bind fun _ => (adjust f .close).bind fun _ => log .returned

theorem exit_eq (f : File) (w : World) : store (exitLoop f) w = w.exitLoop f := by
  change store ((adjust f .close).bind fun _ => log .returned) (w.log .done) = _
  rw [store_then,adjust_eq,World.exitLoop]
  dsimp only
  cases (w.log .done).adjust f .close <;> rfl

def each (f : File) (item : List Command) : Code Unit :=
  (pull f).bind fun _ => (block f item).bind fun _ =>
    .read fun w => .write {w with localIndex := none} (.done ())

def loop (f : File) (xs : List (List Command)) : Code Unit :=
  (Flow.Series.compile (each f) xs).bind fun _ => exitLoop f

theorem loop_iff {f : File} {xs : List (List Command)} {w t : World} :
    Flow.Runs machine (loop f xs) w () t ↔ Loop f w xs t := by
  induction xs generalizing w with
  | nil =>
    change Flow.Runs machine (exitLoop f) w () t ↔ _
    rw [store_iff,exit_eq]
    exact ⟨Loop.done,fun h => by cases h; assumption⟩
  | cons x xs ih =>
    rw [loop,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,u,body,quit⟩
      obtain ⟨s,item,more⟩ := Flow.Series.cons.mp body
      rw [each,Flow.Runs.bind_iff] at item
      obtain ⟨⟨⟩,p,head,rest⟩ := item
      rw [store_iff,pull_eq] at head
      rw [Flow.Runs.bind_iff] at rest
      obtain ⟨⟨⟩,mid,commands,clear⟩ := rest
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at clear
      cases clear.2
      exact .next head (block_iff.mp commands) (ih.mp (Flow.Runs.bind_iff.mpr ⟨(),u,more,quit⟩))
    · intro h
      cases h with
      | next head ran rest =>
        obtain ⟨⟨⟩,u,more,quit⟩ := Flow.Runs.bind_iff.mp (ih.mpr rest)
        refine ⟨(),u,Flow.Series.cons.mpr ⟨_,?_,more⟩,quit⟩
        rw [each,Flow.Runs.bind_iff]
        refine ⟨(),_,?_,Flow.Runs.bind_iff.mpr ⟨(),_,block_iff.mpr ran,.read (.write .done)⟩⟩
        rw [store_iff,pull_eq]
        exact head

end JsProof.Test262.PromiseBarrierComposition
