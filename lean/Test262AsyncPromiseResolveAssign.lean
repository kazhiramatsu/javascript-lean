import Test262AsyncPromiseResolveSyntax

/-!
The fixed left-hand side designates a mutable variable. The witness keeps both the evaluated argument and the world after the resolver. Replaying an ignored invocation may still require evaluating its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod
open Async (bind_some)

def resolver (w : World) (cap : Pair) (requested : Async.Outcome) :
    Option (Async.Value × World) := do
  let t ← w.attempt cap requested
  return (Async.undef,t)

def assign (s : World) (cap : Pair) (request : Request) : Option Receipt := do
  guard (decide (s.read "returnValue" = some (.scalar .null)))
  let (v,t) ← s.eval {} request.argument
  let requested := Async.outcome request.reject v
  let (value,u) ← resolver t cap requested
  return ⟨cap,requested,t,u,value⟩

structure Assigned (s : World) (cap : Pair) (request : Request) (r : Receipt) : Prop where
  initialized : s.read "returnValue" = some (.scalar .null)
  function : r.cap = cap
  argument : ∃ v, s.eval {} request.argument = some (v,r.entered) ∧
    r.requested = Async.outcome request.reject v
  attempt : r.entered.attempt r.cap r.requested = some r.exited
  returned : r.returned = Async.undef

variable {s t : World} {cap : Pair} {request : Request} {r : Receipt}

theorem resolver_iff {x : Async.Value} {a : Async.Outcome} :
    resolver s cap a = some (x,t) ↔ s.attempt cap a = some t ∧ x = Async.undef := by
  unfold resolver
  constructor
  · intro read
    obtain ⟨_,call,read⟩ := bind_some read
    cases read
    exact ⟨call,rfl⟩
  · rintro ⟨h,rfl⟩
    rw [h]
    rfl

theorem assign_iff :
    assign s cap request = some r ↔ Assigned s cap request r := by
  unfold assign
  constructor
  · intro h
    obtain ⟨init,h⟩ := AsyncPromiseIter.guardSome h
    obtain ⟨⟨v,u⟩,arg,h⟩ := bind_some h
    obtain ⟨⟨_,_⟩,called,h⟩ := bind_some h
    obtain ⟨attempt,returned⟩ := resolver_iff.mp called
    cases h
    exact ⟨of_decide_eq_true init,rfl,⟨v,arg,rfl⟩,attempt,returned⟩
  · rintro ⟨init,identity,⟨v,arg,req⟩,attempt,returned⟩
    subst cap
    have ok := decide_eq_true init
    rw [ok,arg]
    change (resolver r.entered r.cap (Async.outcome request.reject v) >>= _) = _
    rw [← req,resolver_iff.mpr ⟨attempt,returned⟩]
    rfl

theorem Assigned.effects (h : Assigned s cap request r) : Segment s r.written := by
  obtain ⟨_,argument,_⟩ := h.argument
  change Segment s r.exited
  exact (Segment.eval argument).trans (Segment.attempt h.attempt)

theorem Assigned.readback (h : Assigned s cap request r) :
    r.written.read "returnValue" = some Async.undef ∧
    r.written.tasks = r.exited.tasks ∧ r.written.trace = r.exited.trace ∧
    r.written.claimed.contains cap.token = true := by
  refine ⟨?_,rfl,rfl,?_⟩
  · unfold Receipt.written
    rw [h.returned]
    rfl
  · rw [← h.function]
    change r.exited.claimed.contains r.cap.token = true
    exact committed h.attempt

theorem Assigned.ignored (h : Assigned s cap request r)
    (previous : r.entered.claimed.contains cap.token = true) :
    r.exited = r.entered ∧ r.returned = Async.undef := by
  have old : r.entered.claimed.contains r.cap.token = true := by rw [h.function]; exact previous
  exact ⟨Option.some.inj (h.attempt.symm.trans (PromiseMethod.ignored old _)),h.returned⟩

theorem Assigned.retained (h : Assigned s cap request r)
    (more : Delta r.written.record t.record) (later : Async.Outcome) :
    resolver t cap later = some (Async.undef,t) :=
  resolver_iff.mpr ⟨PromiseMethod.ignored (more.kept h.readback.2.2.2) _,rfl⟩

-- An exception thrown after a successful call tries the reject function
-- of the *same* pair. This theorem includes thenables still pending.
theorem throw_after_call {a : Async.Outcome}
    (first : s.attempt cap a = some t) (e : Async.Value) :
    resolver t cap (.rejected e) = some (Async.undef,t) :=
  resolver_iff.mpr ⟨resolve_once first _,rfl⟩

end JsProof.Test262.AsyncPromiseResolve
