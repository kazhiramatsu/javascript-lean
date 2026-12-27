import Test262AsyncPromiseOrderRead
import Test262AsyncPromiseOrderPost

/-!
Certificates for ordered combinator scripts. Both profiles load promiseHelper.js. The additional include is required only for the compareArray originals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
def Pass (compare strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse compare ts = some f ∧ f.Success last

theorem pass {src header body : String} {compare : Bool} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse compare ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass compare strict (script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,read,done⟩

theorem Pass.checked {compare strict : Bool} {effective : String}
    (ok : Pass compare strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse compare ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,read,done⟩ := ok
  exact ⟨ts,f,lex,read,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {compare strict : Bool} {effective : String}
    (ok : Pass compare strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse compare ts = some f ∧
      f.compare = compare ∧ f.Success last ∧ f.Post last := by
  obtain ⟨ts,f,last,lex,read,done⟩ := ok
  exact ⟨ts,f,last,lex,read,(parsed read).2.2,done,done.post⟩

theorem successive_prefix {n : Nat} {xs ys : Sequence}
    (ok : PromiseMethod.successive n (xs ++ ys) = true) :
    PromiseMethod.successive n xs = true := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.cons_append,PromiseMethod.successive] at ok
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [PromiseMethod.successive]
    exact Bool.and_eq_true_iff.mpr ⟨head,ih rest⟩

theorem File.Success.boundaries {f : File} {s : State} {e : Entry}
    (ok : f.Success s) (event : e ∈ s.entries) :
    PromiseMethod.successive 0 e.before = true ∧
    PromiseMethod.successive 0 e.after = true ∧
    ∀ xs ys, e.after = xs ++ ys → PromiseMethod.successive 0 xs = true := by
  obtain ⟨_,_,during,_,_,_,after,finish⟩ := ok.1.cut event
  have done := ok.2
  unfold File.complete at done
  obtain ⟨done,_⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,_⟩ := Bool.and_eq_true_iff.mp done
  have ordered := (Bool.and_eq_true_iff.mp done).2
  rw [finish] at ordered
  have atEnd := successive_prefix ordered
  refine ⟨?_,atEnd,?_⟩
  · rw [after] at atEnd
    exact successive_prefix atEnd
  · intro xs ys eq
    rw [eq] at atEnd
    exact successive_prefix atEnd

theorem passed_check {events : List Async.Event} {ok : Bool}
    (all : Async.passed events = true) (member : Async.Event.check ok ∈ events) :
    ok = true := by
  induction events with
  | nil => cases member
  | cons x xs ih =>
    cases member with
    | head => exact (Bool.and_eq_true_iff.mp all).1
    | tail _ later =>
      apply ih _ later
      cases x <;> try exact all
      exact (Bool.and_eq_true_iff.mp all).2

theorem File.Success.host_trace {f : File} {s : State} (ok : f.Success s) :
    Async.notifications s.world.host.trace = [Async.undef] ∧
    ∀ b, Async.Event.check b ∈ s.world.host.trace → b = true := by
  have host := ok.post.host
  obtain ⟨notices,checked⟩ := Async.Effects.observed (t := s.world.host) ok.1.effects.host
  exact ⟨notices.symm.trans host.reports,fun _ member =>
    passed_check (checked.symm.trans host.checked) member⟩

end JsProof.Test262.AsyncPromiseOrder
