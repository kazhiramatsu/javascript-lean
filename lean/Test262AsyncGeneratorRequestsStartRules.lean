import Test262AsyncGeneratorRequestsReactionRules

/-!
Three distinct request promises are allocated at 0, 2 and 3. The
producer's first suspension uses id 1. For nested calls, the inner
request is submitted during execution and subscribes before the outer one.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Three (p : Producer) : Stream → Ops → Prop
  | enter {a x b y c z} : Submit (initial p) 0 a x →
      Submit a 2 b y → Submit b 3 c z → Three p c (x ++ y ++ z)

theorem three_iff {p s ops} : eager p = (s,ops) ↔ Three p s ops := by
  constructor
  · intro h
    have chain : Three p (eager p).1 (eager p).2 :=
      .enter (submit_iff.mp rfl) (submit_iff.mp rfl) (submit_iff.mp rfl)
    rw [h] at chain
    exact chain
  · rintro ⟨a,b,c⟩
    unfold eager
    rw [submit_iff.mpr a]
    dsimp only
    rw [submit_iff.mpr b]
    dsimp only
    rw [submit_iff.mpr c]

inductive Release (s : Stream) : Stream → Ops → Prop
  | idle : s.resolver = none → Release s s []
  | ready {id} : s.resolver = some id →
      Release s {s with counter := s.counter+1} [.settle id (.fulfilled (scalar (s.counter+1)))]

theorem release_iff {s : Stream} {t ops} : s.release = (t,ops) ↔ Release s t ops := by
  constructor
  · intro h
    cases q : s.resolver with
    | none => rw [Stream.release,q] at h; cases h; exact .idle q
    | some id => rw [Stream.release,q] at h; cases h; rw [← q]; exact .ready q
  · intro h
    cases h with
    | idle q | ready q => rw [Stream.release,q]

def subscriptions (c : Triple Watch) : Ops := [
  .alloc,.on c.first.item.promise (.callback 4 ⟨0,c.first.item.promise,c.first.expected,.simple⟩),
  .alloc,.on c.second.item.promise (.callback 5 ⟨1,c.second.item.promise,c.second.expected,.simple⟩),
  .alloc,.on c.third.item.promise (.callback 6 ⟨2,c.third.item.promise,c.third.expected,.simple⟩),
  .alloc,
  .alloc,.on 4 (.collect 0 8 7),
  .alloc,.on 5 (.collect 1 9 7),
  .alloc,.on 6 (.collect 2 10 7),
  .alloc,.on 7 (.finish 0 11 .success)]

theorem subscriptions_eq (c : Triple Watch) : aggregate c = subscriptions c := rfl

def listening (after : Values.Datum) (c : Triple Selection) : Ops := [
  .alloc,.on c.first.item.promise (.awaitValue 4 (c.first.job 0 (some after))
    [c.second.job 1 none,c.third.job 2 none]),
  .alloc,.on 4 (.finish 0 5 .success)]

theorem listening_eq (n : Values.Datum) (c : Triple Selection) :
    awaitClient n c = listening n c := rfl

def initialTest (before : Values.Datum) : Check := ⟨scalar 0,.scalar before⟩

inductive Enter : Program → Actor → Ops → Prop
  | joined {p c s x t y} : Three p s x → Release s t y →
      Enter (.joined p c) ⟨t,{waiting := [0,1,2]}⟩ (x ++ subscriptions c ++ y)
  | waiting {before after c s x t y} : scalar 0 = .scalar before →
      Three .deferred s x → Release s t y →
      Enter (.waiting before after c) ⟨t,{witnesses := [initialTest before]}⟩
        (x ++ listening after c ++ y)
  | failed {before after c} : scalar 0 ≠ .scalar before →
      Enter (.waiting before after c)
        ⟨initial .deferred,{witnesses := [initialTest before]}⟩ []
  | nested {xs c s x t y} : Submit (operating xs) 1 s x →
      Pump {s with marked := true} 4 t y →
      Enter (.nested xs c) ⟨t,{}⟩ (.alloc :: (x ++
        [.alloc,.on 1 (.callback 2 ⟨1,1,c.second,.reentrant⟩),.alloc,.on 2 (.finish 1 3 .catchOnly)] ++
        y ++ [.alloc,.on 0 (.callback 5 ⟨0,0,c.first,.early c.third⟩),.alloc,.on 5 (.finish 0 6 .catchOnly)]))

theorem enter_rule (p : Program) : Enter p p.start.1 p.start.2 := by
  cases p with
  | joined p c => exact .joined (three_iff.mp rfl) (release_iff.mp rfl)
  | nested xs c => exact .nested (submit_iff.mp rfl) (pump_iff.mp rfl)
  | waiting before after c =>
    rw [Program.start,beginWaiting]
    dsimp only
    cases h : (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok with
    | true => exact .waiting ((Async.Value.same_iff ..).mp h) (three_iff.mp rfl) (release_iff.mp rfl)
    | false =>
      apply Enter.failed
      intro bad
      have ok : (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok = true :=
        (Async.Value.same_iff ..).mpr bad
      rw [ok] at h
      cases h

theorem enter_iff {p : Program} {s ops} : p.start = (s,ops) ↔ Enter p s ops := by
  constructor
  · intro h
    have e := enter_rule p
    rw [h] at e
    exact e
  · intro h
    cases h with
    | joined a b =>
      rw [Program.start,beginJoined,three_iff.mpr a]
      dsimp only
      rw [release_iff.mpr b]
      rfl
    | nested a b =>
      rw [Program.start,beginNested,submit_iff.mpr a]
      dsimp only
      rw [pump_iff.mpr b]
      rfl
    | @waiting before after c s x t y eq a b =>
      have ok : (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok = true :=
        (Async.Value.same_iff ..).mpr eq
      rw [Program.start,beginWaiting]
      dsimp only
      rw [ok,three_iff.mpr a]
      dsimp only
      rw [release_iff.mpr b]
      rfl
    | @failed before after c neq =>
      have bad : ¬ (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok = true :=
        fun ok => neq ((Async.Value.same_iff ..).mp ok)
      rw [Program.start,beginWaiting]
      dsimp only
      rw [ite_eq_right bad]
      rfl

end JsProof.Test262.AsyncGeneratorRequests
