import Test262PromiseMethodCalls

/-!
The same shared token guards both functions even when resolution merely
enqueues work. Rejection bypasses then entirely. A poisoned getter is
observed synchronously, and self-resolution takes precedence over Get.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (Outcome)

theorem Delta.kept {s t : Record} {id : Nat} (h : Delta s t)
    (old : s.claimed.contains id = true) : t.claimed.contains id = true := by
  obtain ⟨events,_,_,counts⟩ := h.events
  have eq := counts id
  unfold used at eq
  rw [old] at eq
  cases now : t.claimed.contains id with
  | true => rfl
  | false =>
    rw [now] at eq
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
      (Nat.le_add_right 1 (wins id events)))
    exact False.elim (ne eq)

variable {s t : World} {cap : Pair} {r : Outcome} {ks : List Tag} {v : Async.Value}

theorem committed (h : s.attempt cap r = some t) : t.claimed.contains cap.token = true := by
  unfold World.attempt at h
  cases old : s.claimed.contains cap.token <;> rw [old] at h
  · apply (Segment.finish (s := s.claim cap r) h).effects.kept
    change (cap.token :: s.claimed).contains cap.token = true
    rw [List.contains_cons,Bool.or_eq_true]
    exact .inl (Nat.beq_refl _)
  · cases h; exact old

theorem ignored (old : s.claimed.contains cap.token = true) (later : Outcome) :
    s.attempt cap later = some s := by
  rw [World.attempt,old]
  rfl

theorem resolve_once (h : s.attempt cap r = some t) (later : Outcome) :
    t.attempt cap later = some t := ignored (committed h) later

theorem reused (s : World) (id : Nat) :
    immediate s false (.promise id) = some (id,s) := rfl

theorem settled_now {id : Nat} (pending : s.tasks.lookup id = some (.pending ks))
    (ok : r.supported = true) :
    s.settle id r = some { s.log (.settle id r) with tasks := s.tasks.notify id ks r } := by
  unfold World.settle
  rw [pending,Async.State.settle_pending pending r ok]
  rfl

theorem reject_now (first : s.claimed.contains cap.token = false)
    (pending : s.tasks.lookup cap.dest = some (.pending ks)) (reason : Async.Value) :
    let out := Outcome.rejected reason
    s.attempt cap out = some { (s.claim cap out).log (.settle cap.dest out) with
      tasks := s.tasks.notify cap.dest ks out } := by
  intro out
  rw [World.attempt,first]
  exact settled_now (s := s.claim cap out) (r := out) pending rfl

theorem self_resolution (first : s.claimed.contains cap.token = false)
    (pending : s.tasks.lookup cap.dest = some (.pending ks)) :
    let attempt := Outcome.fulfilled (.promise cap.dest)
    let result := Outcome.rejected (.object s.nextObject)
    ∃ t, s.attempt cap attempt = some t ∧ t.tasks.lookup cap.dest = some (.settled result) ∧
      t.typeErrors = s.nextObject :: s.typeErrors ∧ t.nextObject = s.nextObject + 1 ∧
      t.trace = s.trace ++ [.claim cap attempt,.self cap.dest s.nextObject,.settle cap.dest result] ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks result := by
  intro attempt result
  rw [World.attempt,first]
  let u := (s.claim cap attempt).newTypeError cap.dest
  change ∃ t, (s.claim cap attempt).finish cap.dest attempt = some t ∧ _
  have close := settled_now (s := u) (r := result) pending rfl
  refine ⟨{ u.log (.settle cap.dest result) with tasks := s.tasks.notify cap.dest ks result },
    ?_,s.tasks.put_here cap.dest (.settled result),rfl,rfl,?_,rfl⟩
  · unfold attempt World.finish
    rw [ite_eq_left rfl]
    exact close
  · change ((s.trace ++ [_]) ++ [_]) ++ [_] = _
    rw [List.append_assoc,List.append_assoc]
    rfl

def nonScalar : Async.Value → Bool
  | .scalar _ => false
  | _ => true

theorem get_after_claim (first : s.claimed.contains cap.token = false)
    (object : nonScalar v = true) (ne : v ≠ .promise cap.dest) :
    s.attempt cap (.fulfilled v) =
      (s.claim cap (.fulfilled v)).readThen cap.dest v := by
  rw [World.attempt,first]
  change (s.claim cap (.fulfilled v)).finish cap.dest (.fulfilled v) = _
  unfold World.finish
  rw [ite_eq_right ne]
  cases v <;> first | rfl | cases object

theorem callable_then {m : Method} (first : s.claimed.contains cap.token = false)
    (object : nonScalar v = true) (ne : v ≠ .promise cap.dest)
    (method : s.getThen v = .callable m) :
    ∃ t, s.attempt cap (.fulfilled v) = some t ∧
      t.tasks.lookup cap.dest = s.tasks.lookup cap.dest ∧
      t.tasks.queue = s.tasks.queue ++ [deferredJob cap.dest v m] ∧
      t.trace = s.trace ++ [.claim cap (.fulfilled v),.get v,.deferred cap.dest v] ∧
      ∀ later, t.attempt cap later = some t := by
  let a := s.claim cap (.fulfilled v)
  let t := (a.log (.get v)).defer cap.dest v m
  have selected : a.getThen v = .callable m := method
  have done : s.attempt cap (.fulfilled v) = some t := by
    rw [get_after_claim first object ne]
    change a.readThen cap.dest v = _
    unfold World.readThen
    rw [selected]
  refine ⟨t,done,rfl,rfl,?_,resolve_once done⟩
  change ((s.trace ++ [_]) ++ [_]) ++ [_] = _
  rw [List.append_assoc,List.append_assoc]
  rfl

theorem getter_throws {x : Expr} {reason : Async.Value} {u : World}
    (first : s.claimed.contains cap.token = false)
    (object : nonScalar v = true) (ne : v ≠ .promise cap.dest)
    (method : s.getThen v = .accessor x)
    (thrown : ((s.claim cap (.fulfilled v)).log (.get v)).eval {} x = some (reason,u)) :
    s.attempt cap (.fulfilled v) = u.settle cap.dest (.rejected reason) := by
  rw [get_after_claim first object ne]
  have selected : (s.claim cap (.fulfilled v)).getThen v = .accessor x := method
  unfold World.readThen
  rw [selected]
  dsimp only
  rw [thrown]
  rfl

end JsProof.Test262.PromiseMethod
