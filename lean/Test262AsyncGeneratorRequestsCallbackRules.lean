import Test262AsyncGeneratorRequestsResumeRules

/-!
The outer callback may issue a third request while the generator is
already running. Both assertion lists short-circuit. A failed first list
must not increment the observed ordinal or enter the second list.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Follow (fresh : Nat) (s : Actor) : Role → Actor → Ops → Prop
  | none : Follow fresh s .simple s []
  | inner : Follow fresh s .reentrant s []
  | outer {last t ops} : Submit s.stream fresh t ops →
      Follow fresh s (.early last) ⟨t,s.log⟩ (ops ++ [
        .alloc,.on fresh (.callback (nextId fresh ops) ⟨2,fresh,last,.simple⟩),
        .alloc,.on (nextId fresh ops) (.finish 2 (nextId fresh ops+1) .report)])

theorem follow_iff {fresh s role t ops} :
    nextWatch fresh s role = (t,ops) ↔ Follow fresh s role t ops := by
  constructor
  · intro h
    cases role with
    | simple => cases h; exact .none
    | reentrant => cases h; exact .inner
    | early last =>
      have eq : Follow fresh s (.early last) (nextWatch fresh s (.early last)).1
          (nextWatch fresh s (.early last)).2 := .outer (submit_iff.mp rfl)
      rw [h] at eq
      exact eq
  · intro h
    cases h with
    | none | inner => rfl
    | outer sub => rw [nextWatch,submit_iff.mpr sub]; rfl

def Good (tests : List Check) := ∀ t ∈ tests, t.actual = t.expected

def firstLog (s : Actor) (c : Expect) (v : Async.Value) (d : Bool) :=
  (s.log.read c.request v d).append (c.role.tests s.stream.marked)

def secondLog (s : Actor) (c : Expect) (v : Async.Value) (d : Bool) :=
  let a := firstLog s c v d
  let n := a.order+1
  Actor.mk s.stream {(a.append (c.watch.tests n v d)) with order := n}

inductive Callback (fresh : Nat) (s : Actor) (child : Nat) (c : Expect)
    (v : Async.Value) (d : Bool) : Actor → Ops → Prop
  | failedRole : ¬ Good (c.role.tests s.stream.marked) →
      Callback fresh s child c v d ⟨s.stream,firstLog s c v d⟩
        [.settle child (.rejected (.testError child))]
  | failedFields : Good (c.role.tests s.stream.marked) →
      ¬ Good (c.watch.tests ((firstLog s c v d).order+1) v d) →
      Callback fresh s child c v d (secondLog s c v d) [.settle child (.rejected (.testError child))]
  | success {t ops} : Good (c.role.tests s.stream.marked) →
      Good (c.watch.tests ((firstLog s c v d).order+1) v d) →
      Follow fresh (secondLog s c v d) c.role t ops →
      Callback fresh s child c v d t (ops ++ [.settle child unitResult])

theorem good_iff {tests} : passed tests = true ↔ Good tests := passed_iff tests

theorem fail_iff {tests} : passed tests = false ↔ ¬ Good tests := by
  rw [← good_iff]
  cases passed tests <;> decide

theorem callback_rule (f s id c v d) :
    Callback f s id c v d (callback f s id c v d).1 (callback f s id c v d).2 := by
  unfold callback
  dsimp only
  cases a : passed (c.role.tests s.stream.marked) with
  | false => exact .failedRole (fail_iff.mp a)
  | true =>
    cases b : passed (c.watch.tests (((s.log.read c.request v d).append
        (c.role.tests s.stream.marked)).order+1) v d) with
    | false => exact .failedFields (good_iff.mp a) (fail_iff.mp b)
    | true => exact .success (good_iff.mp a) (good_iff.mp b) (follow_iff.mp rfl)

theorem callback_iff {f s id c v d t ops} :
    callback f s id c v d = (t,ops) ↔ Callback f s id c v d t ops := by
  constructor
  · intro h
    have a := callback_rule f s id c v d
    rw [h] at a
    exact a
  · intro h
    cases h with
    | failedRole a =>
      unfold callback
      dsimp only
      rw [fail_iff.mpr a]
      rfl
    | failedFields a b =>
      unfold callback
      unfold firstLog at b
      dsimp only
      rw [good_iff.mpr a,fail_iff.mpr b]
      rfl
    | success a b step =>
      have next := follow_iff.mpr step
      unfold secondLog firstLog at next
      unfold firstLog at b
      unfold callback
      dsimp only at next ⊢
      rw [good_iff.mpr a,good_iff.mpr b,next]
      rfl

end JsProof.Test262.AsyncGeneratorRequests
