import Test262PromiseBarrier

/-!
A second simulation counts iterator pulls independently of user callbacks. Every published result has exactly the input cardinality. Race performs the same number of synchronous pulls with no guarded slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
open Async (bind_some)

structure Size where
  cursor : Nat
  slots : Nat
  looping : Bool
  deriving Repr

def World.size (w : World) : Size :=
  ⟨w.cursor,w.progress.now.slots.length,w.progress.now.looping⟩

def Size.apply (s : Size) : Change → Size
  | .reserve => {s with slots := s.slots + 1}
  | .close => {s with looping := false}
  | .set .. => s

def Method.size (m : Method) (n : Nat) (looping : Bool) : Size :=
  if m.aggregate then ⟨n,n,looping⟩ else ⟨n,0,true⟩

theorem Delivered.size {w t : World} {f : File} {r : Receipt} (d : Delivered w f r t) :
    t.size = w.size := by
  obtain ⟨save,_,_,done⟩ := d.assignment
  rw [done.effect]
  cases save <;> rfl

theorem signal_size {w t : World} {f : File} {c : Change} {s : Signal}
    (h : w.onSignal f c s = some t) : t.size = w.size := by
  cases s with
  | wait | duplicate => cases h; rfl
  | publish ys =>
    have d : Delivered (w.prepare (f.payment c ys)) f (f.payment c ys) t := deliver_iff.mp h
    rw [d.size]
    unfold World.prepare
    cases (f.payment c ys).channel <;> rfl

theorem Step.size {g t : Gate} {s : Signal} {c : Change} (h : Step g c t s) (n : Nat) :
    Size.mk n t.slots.length t.looping = (Size.mk n g.slots.length g.looping).apply c := by
  cases h with
  | reserve => simp [Size.apply,List.length_append]
  | close | duplicate => rfl
  | set p =>
    have k := (committed p).size
    simp [Size.apply,k]

theorem trigger_size {w t : World} {f : File} {c : Change} {z : Reply}
    (h : w.trigger f c = some (t,z)) : t.size = w.size.apply c := by
  obtain ⟨⟨p,s⟩,next,more⟩ := bind_some h
  obtain ⟨out,done,eq⟩ := bind_some more
  cases eq
  rw [signal_size done]
  exact (Tape.advance_iff.mp next).1.size w.cursor

theorem change_size {w t : World} {f : File} {c : Change}
    (h : w.change f c = some t) : t.size = w.size.apply c := by
  cases p : w.trigger f c with
  | none => simp [World.change,p] at h
  | some pair =>
    obtain ⟨out,z⟩ := pair
    simp [World.change,p] at h
    subst t
    exact trigger_size p

theorem invoke_size {w t : World} {f : File} {fn : Callback} {v : Atom} {z : Reply}
    (h : w.invoke f fn v = some (t,z)) : t.size = w.size := by
  cases fn with
  | element i r =>
    exact trigger_size (w := w.log (.invoke (.element i r) v)) (c := .set i ⟨r,v⟩)
      (f := f) (z := z) h
  | direct r =>
    let before := w.log (.invoke (.direct r) v)
    let receipt : Receipt := ⟨.direct,r,.direct v⟩
    change (do
      let result ← before.deliver f receipt
      pure (result,Reply.undef)) = some (t,z) at h
    obtain ⟨_,p,eq⟩ := bind_some h
    cases eq
    exact (deliver_iff.mp p).size

theorem step_size {w t : World} {f : File} {x : Command}
    (h : w.step f x = some t) : t.size = w.size := by
  cases x with
  | observe o =>
    change w.verify f.method none [o] = some t at h
    rw [(verify_iff.mp h).effect]
    rfl
  | increment r => cases r <;> cases h <;> rfl
  | save key r =>
    rw [World.step] at h
    obtain ⟨_,_,eq⟩ := bind_some h
    cases eq
    rfl
  | call target value check =>
    rw [World.step] at h
    obtain ⟨fn,_,more⟩ := bind_some h
    obtain ⟨⟨out,result⟩,ran,eq⟩ := bind_some more
    have size := invoke_size ran
    cases check <;> cases result <;> cases eq <;> exact size

theorem Runs.size {w t : World} {f : File} {xs : List Command} (h : Runs f w xs t) :
    t.size = w.size := by
  induction h with
  | empty => rfl
  | cons step _ ih => exact ih.trans (step_size step)

theorem adjust_size {w t : World} {f : File} {c : Change}
    (h : w.adjust f c = some t) :
    t.size = if f.method.aggregate then w.size.apply c else w.size := by
  unfold World.adjust at h
  cases e : f.method.aggregate <;> rw [e] at h
  · cases h; rfl
  · exact change_size (f := f) (c := c) h

theorem pull_size {w t : World} {f : File} {n : Nat}
    (h : w.pull f = some t) (start : w.size = f.method.size n true) :
    t.size = f.method.size (n+1) true := by
  unfold World.pull at h
  obtain ⟨out,p,eq⟩ := bind_some h
  cases eq
  have size := adjust_size p
  have same : ((w.log (.next w.cursor)).log (.identity w.cursor)).size = w.size := rfl
  rw [same,start] at size
  have cursor : w.cursor = (f.method.size n true).cursor := congrArg Size.cursor start
  change Size.mk (w.cursor + 1) out.size.slots out.size.looping = _
  rw [size,cursor]
  unfold Method.size
  cases f.method.aggregate <;> rfl

theorem exit_size {w t : World} {f : File} {n : Nat}
    (h : w.exitLoop f = some t) (start : w.size = f.method.size n true) :
    t.size = f.method.size n false := by
  unfold World.exitLoop at h
  obtain ⟨out,p,eq⟩ := bind_some h
  cases eq
  have size := adjust_size p
  have same : (w.log .done).size = w.size := rfl
  rw [same,start] at size
  change out.size = _
  rw [size]
  unfold Method.size
  cases f.method.aggregate <;> rfl

theorem Loop.size {w t : World} {f : File} {items : List (List Command)}
    (h : Loop f w items t) {n : Nat} (start : w.size = f.method.size n true) :
    t.size = f.method.size (n + items.length) false := by
  induction h generalizing n with
  | done exit => exact exit_size exit start
  | next pull run _ ih =>
    have step := run.size.trans (pull_size pull start)
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ih (n := n+1) step

theorem File.Execution.size {f : File} {helper : Helpers} {t : World}
    (run : f.Execution helper t) : t.size = f.method.size f.items.length false := by
  obtain ⟨a,b,pre,during,post⟩ := run.evaluation.stages
  have start : a.construct.size = f.method.size 0 true := by
    rw [pre.effect]
    unfold Method.size
    cases f.method.aggregate <;> rfl
  have h := post.size.trans (during.size start)
  rw [Nat.zero_add] at h
  exact h

theorem File.Execution.inputs {f : File} {helper : Helpers} {t : World}
    (run : f.Execution helper t) :
    t.cursor = f.items.length ∧
    (f.method.aggregate = true → t.progress.now.slots.length = f.items.length ∧
      t.progress.now.looping = false) ∧
    (f.method.aggregate = false → t.progress.now.slots = [] ∧ deposits t.received = []) := by
  have size := run.size
  unfold World.size Method.size at size
  cases m : f.method.aggregate <;> rw [m] at size
  · have parts := Size.mk.inj size
    have empty : t.progress.now.slots = [] := List.eq_nil_of_length_eq_zero parts.2.1
    have nil : deposits t.received = [] := by
      rcases run.post.exact with ⟨_,ok⟩|⟨_,_,_,closed,_⟩
      · exact ok
      · rw [parts.2.2] at closed; cases closed
    exact ⟨parts.1,(fun h => by cases h),fun _ => ⟨empty,nil⟩⟩
  · have parts := Size.mk.inj size
    exact ⟨parts.1,fun _ => parts.2,fun h => by cases h⟩

theorem File.Execution.length {f : File} {helper : Helpers} {t : World}
    (run : f.Execution helper t) {ys : List Answer} (published : ys ∈ publications t.progress.log) :
    ys.length = f.items.length := by
  have prior := run.post.aligned.tracked.present published
  have enough : f.method.aggregate = true := by
    have size := run.size
    unfold Method.size at size
    cases m : f.method.aggregate with
    | false =>
      rw [m] at size
      have active : t.progress.now.looping = true := (Size.mk.inj size).2.2
      rw [prior.2.1] at active
      cases active
    | true => rfl
  have h := (run.inputs.2.1 enough).1
  rw [prior.2.2,List.length_map] at h
  exact h

end JsProof.Test262.PromiseBarrier
