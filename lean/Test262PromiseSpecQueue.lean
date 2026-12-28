import Test262PromiseSpecCommand

/-!
Transfer from command lists to whole FIFO derivations. No upper bound on
the number of jobs or on the size of a client store is assumed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

open Reactions (Runs)

/-- Obligations for an independently specified callback language. -/
structure Implements (d : Driver K D) (c : Client K D) : Prop where
  start : ∀ x ops, d.start = some (x,ops) ↔ c.start x ops
  react : ∀ fresh x j y ops, d.next fresh x j = some (y,ops) ↔ c.react fresh x j y ops
  accept : ∀ x, d.accept x = true ↔ c.accept x

/-- The queue theorem also applies when the client is treated as an
opaque executable. This instance establishes no independent property
of callback code. -/
def callbacks (d : Driver K D) : Client K D where
  start x ops := d.start = some (x,ops)
  react fresh x j y ops := d.next fresh x j = some (y,ops)
  accept x := d.accept x = true

theorem opaque_client (d : Driver K D) : Implements d (callbacks d) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩

variable {d : Driver K D} {c : Client K D} {x z : D}
  {m n : Machine K} {s t : World K D} {jobs : List (Job K)}

theorem send_sound {tasks : Async.State K} {out : AsyncEdge.Transition K D}
    (rep : Represents tasks m) (h : AsyncEdge.send tasks out = some t) :
    ∃ ops n, out = some (t.data,ops) ∧ Segment m ops n ∧ Represents t.tasks n := by
  unfold AsyncEdge.send at h
  obtain ⟨⟨_,ops⟩,emitted,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,exe,h⟩ := AsyncEdge.bind_some h
  cases h
  obtain ⟨_,seg,post⟩ := issue_sound rep exe
  exact ⟨_,_,emitted,seg,post⟩

theorem sent {tasks final : Async.State K} {out : AsyncEdge.Transition K D} {ops}
    (data : out = some (x,ops)) (done : AsyncEdge.issue tasks ops = some final) :
    AsyncEdge.send tasks out = some ⟨x,final⟩ := by
  rw [data]
  change (AsyncEdge.issue tasks ops >>= fun u => some (AsyncEdge.World.mk x u)) = _
  rw [done]
  rfl

theorem drain_sound (law : Implements d c) (rep : Represents s.tasks m)
    (h : Runs d.engine s jobs t) :
    ∃ n, Drain c s.data m jobs t.data n ∧ Represents t.tasks n := by
  induction h generalizing m with
  | idle idle =>
    exact ⟨_,.idle (rep.fifo.symm.trans idle),rep⟩
  | @next w v u j js hist pending step _ ih =>
    have q := rep.fifo.symm.trans (show w.tasks.queue = j :: js from pending)
    obtain ⟨ops,o,react,seg,post⟩ := send_sound (rep.pop q) step
    change d.next w.tasks.fresh w.data j = some (v.data,ops) at react
    rw [rep.count] at react
    obtain ⟨_,rest,last⟩ := ih post
    exact ⟨_,.next q ((law.react _ _ _ _ _).mp react) seg rest,last⟩

theorem Drain.execute (h : Drain c x m jobs z n) (law : Implements d c)
    {tasks : Async.State K} (rep : Represents tasks m) :
    ∃ final, Runs d.engine ⟨x,tasks⟩ jobs ⟨z,final⟩ ∧ Represents final n := by
  induction h generalizing tasks with
  | idle q => exact ⟨_,.idle (rep.fifo.trans q),rep⟩
  | @next x m j js y ops n hist z u q reaction seg _ ih =>
    obtain ⟨mid,issued,next⟩ := seg.execute (rep.pop q)
    obtain ⟨last,rest,done⟩ := ih next
    refine ⟨_,.next (rep.fifo.trans q) ?_ rest,done⟩
    have emitted := (law.react _ _ _ _ _).mpr reaction
    rw [← rep.count] at emitted
    exact sent emitted issued

theorem start_sound (law : Implements d c) (start : d.launch = some s)
    (run : Runs d.engine s jobs t) :
    ∃ n, Evaluate c jobs t.data n ∧ Represents t.tasks n := by
  obtain ⟨_,_,init,seg,rep⟩ := send_sound empty start
  obtain ⟨_,trace,post⟩ := drain_sound law rep run
  exact ⟨_,⟨_,_,_,(law.start _ _).mp init,seg,trace⟩,post⟩

theorem Evaluate.execute (ev : Evaluate c jobs z n) (law : Implements d c) :
    ∃ s final, d.launch = some s ∧ Runs d.engine s jobs ⟨z,final⟩ ∧ Represents final n := by
  obtain ⟨_,_,_,init,seg,run⟩ := ev
  obtain ⟨tasks,issued,rep⟩ := seg.execute empty
  obtain ⟨_,trace,final⟩ := run.execute law rep
  exact ⟨_,_,sent ((law.start _ _).mpr init) issued,trace,final⟩

end JsProof.Test262.PromiseSpec
