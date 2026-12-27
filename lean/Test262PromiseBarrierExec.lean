import Test262PromiseBarrierMethod

/-!
Conservation between two independent parts of a run. Each publication of an element array has one matching non-direct user handler receipt. Direct user callbacks may be invoked repeatedly, without altering the publication history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
open Async (bind_some)

def Channel.guarded : Channel → Bool
  | .direct => false
  | _ => true

def deposits : List Receipt → List Payload
  | [] => []
  | r :: rs => if r.channel.guarded then r.payload :: deposits rs else deposits rs

theorem File.guarded (f : File) (c : Change) : (f.channel c).guarded = true := by
  cases c with
  | reserve | set => rfl
  | close =>
    obtain ⟨m,h,_,_,_⟩ := f
    cases h <;> cases m <;> rfl

structure Aligned (f : File) (w : World) : Prop where
  tracked : Tracked w.progress
  paid : deposits w.received = (publications w.progress.log).map f.payload

theorem Aligned.initial (f : File) : Aligned f {} := ⟨.initial,rfl⟩

theorem Aligned.same {f : File} {w t : World} (a : Aligned f w)
    (h : t.progress = w.progress) (k : t.received = w.received) : Aligned f t := by
  constructor
  · rw [h]; exact a.tracked
  · rw [k,h]; exact a.paid

theorem Aligned.log {f : File} {w : World} (a : Aligned f w)
    (e : Event) : Aligned f (w.log e) := a.same rfl rfl

theorem Aligned.verify {f : File} {w t : World} {arg : Option Payload}
    {tests : List Observation} (a : Aligned f w)
    (h : w.verify f.method arg tests = some t) : Aligned f t := by
  rw [(verify_iff.mp h).effect]
  exact a.same rfl rfl

structure Delivered (w : World) (f : File) (r : Receipt) (t : World) : Prop where
  assignment : ∃ save checks, f.handler.accept r = some (save,checks) ∧
    Verified (w.credited r save) f.method (some r.payload) checks t
  progress : t.progress = w.progress
  received : t.received = r :: w.received

theorem deliver_iff {w t : World} {f : File} {r : Receipt} :
    w.deliver f r = some t ↔ Delivered w f r t := by
  constructor
  · intro h
    obtain ⟨⟨save,checks⟩,ok,done⟩ := bind_some h
    have verified := verify_iff.mp done
    refine ⟨⟨save,checks,ok,verified⟩,?_,?_⟩ <;> rw [verified.effect] <;> cases save <;> rfl
  · intro h
    obtain ⟨save,checks,ok,verified⟩ := h.assignment
    unfold World.deliver
    rw [ok]
    exact verify_iff.mpr verified

theorem prepared (w : World) (r : Receipt) :
    (w.prepare r).progress = w.progress ∧ (w.prepare r).received = w.received := by
  obtain ⟨channel,_,_⟩ := r
  cases channel <;> exact ⟨rfl,rfl⟩

theorem Aligned.signal {f : File} {w t : World} {c : Change} {p : Tape} {s : Signal}
    (a : Aligned f w) (next : w.progress.advance c = some (p,s))
    (h : World.onSignal {w with progress := p} f c s = some t) : Aligned f t := by
  have tracked := a.tracked.advanced next
  have tape : p.log = (c,s) :: w.progress.log :=
    congrArg Tape.log (Tape.advance_iff.mp next).2
  cases s with
  | wait | duplicate =>
    cases h
    refine ⟨tracked,?_⟩
    change deposits w.received = (publications p.log).map f.payload
    rw [tape]
    exact a.paid
  | publish ys =>
    let r := f.payment c ys
    let before := {w with progress := p}
    have d : Delivered (before.prepare r) f r t := deliver_iff.mp h
    have prior : t.progress = p := d.progress.trans (prepared before r).1
    have logged : t.received = r :: w.received := d.received.trans
      (congrArg (List.cons r) (prepared before r).2)
    constructor
    · rw [prior]; exact tracked
    · rw [prior,logged,tape,deposits,publications,List.map_cons]
      have guard : r.channel.guarded = true := f.guarded c
      rw [guard,a.paid]
      rfl

theorem Aligned.trigger {f : File} {w t : World} {c : Change} {z : Reply}
    (a : Aligned f w) (h : w.trigger f c = some (t,z)) : Aligned f t := by
  obtain ⟨⟨p,s⟩,next,more⟩ := bind_some h
  obtain ⟨out,done,eq⟩ := bind_some more
  cases eq
  exact a.signal next done

theorem Aligned.change {f : File} {w t : World} {c : Change}
    (a : Aligned f w) (h : w.change f c = some t) : Aligned f t := by
  cases p : w.trigger f c with
  | none => simp [World.change,p] at h
  | some pair =>
    obtain ⟨out,z⟩ := pair
    simp [World.change,p] at h
    subst t
    exact a.trigger p

theorem Aligned.invoke {f : File} {w t : World} {v : Atom} {fn : Callback} {z : Reply}
    (a : Aligned f w) (h : w.invoke f fn v = some (t,z)) : Aligned f t := by
  have logged := a.log (.invoke fn v)
  cases fn with
  | element i r => exact logged.trigger (c := .set i ⟨r,v⟩) h
  | direct r =>
    let before := w.log (.invoke (.direct r) v)
    let receipt : Receipt := ⟨.direct,r,.direct v⟩
    change (do
      let result ← before.deliver f receipt
      pure (result,Reply.undef)) = some (t,z) at h
    obtain ⟨out,p,eq⟩ := bind_some h
    cases eq
    have d := deliver_iff.mp p
    constructor
    · rw [d.progress]; exact logged.tracked
    · rw [d.progress,d.received]; exact logged.paid

end JsProof.Test262.PromiseBarrier
