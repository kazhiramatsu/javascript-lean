import Test262ForOfCloseObserve

/-!
The getter may throw before the iterator return method can be
called. Returning null is distinct from throwing and from a callable
method that returns a primitive. The latter increments its counter
before the result check. Body observations occur before all cleanup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
theorem no_body_throw (e : Fault) (s : State) :
    protocol (.error e) s = (.failed e,s) ∧
    protocol (.valueError e) s = (.failed e,(s.emit .done).emit .value) :=
  ⟨rfl,rfl⟩

theorem throwing_generator (e : Fault) :
    let p := Producer.throwing e
    let s := pull p (initialized p)
    s.1 = .failed e ∧ s.2.trace = [.next] ∧ s.2.loops = 0 ∧
      s.2.g.stage = .completed ∧ s.2.g.returns = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem protected_start (inner after : Fault) :
    let p := Producer.protectedYield inner after
    let start := initialized p
    let first := pull p start
    start.g.opened = 0 ∧ first.1 = .item .undef ∧
      first.2.g.stage = .suspended ∧ first.2.starts = 1 ∧
      first.2.g.finalized = 0 ∧ first.2.trace = [.next,.done,.value] ∧
      first.2.g.pull.1 = .failed inner ∧ first.2.g.pull.2.finalized = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem trailing_skipped (inner after : Fault) :
    followed (finallyExit (.raised inner) (.normal (some (.num 1)))) (.raised after) =
        .raised inner ∧
      followed (finallyExit (.leave .undef) (.normal (some (.num 1)))) (.raised after) =
        .leave .undef := ⟨rfl,rfl⟩

theorem close_protected (inner after : Fault) (pending : Exit) (s : State)
    (paused : s.g.stage = .suspended) (finallyReady : s.g.code.cleanup = true) :
    let done := (CleanupFor (.protectedYield inner after)).close pending s
    done.1 = pending ∧ done.2.loops = s.loops ∧
    done.2.g.finalized = s.g.finalized+1 ∧
    done.2.g.stage = .completed ∧ done.2.g.returns = s.g.returns+1 ∧
    done.2.trace = (s.trace ++ [.getReturn]) ++ [.callReturn] := by
  obtain ⟨finished,returned,_,count,_⟩ := close_suspended s.g paused
  rw [finallyReady] at count
  exact ⟨rfl,rfl,count,finished,returned,rfl⟩

theorem method_result (started : Bool) (next : Next) (result : ReturnResult)
    (pending : Exit) (s : State) :
    let p := Producer.object ⟨started,next,.method true result⟩
    let done := (CleanupFor p).close pending s
    done.1 = resolve pending result ∧ done.2.returns = s.returns+1 ∧
    done.2.trace = (s.trace ++ [.getReturn]) ++ [.callReturn] ∧
    done.2.observed = s.observed := ⟨rfl,rfl,rfl,rfl⟩

theorem absent_after_get (started : Bool) (next : Next) (pending : Exit) (s : State) :
    let p := Producer.object ⟨started,next,.getterNull⟩
    let done := (CleanupFor p).close pending s
    done.1 = pending ∧ done.2.gets = s.gets+1 ∧ done.2.returns = s.returns ∧
    done.2.trace = s.trace ++ [.getReturn] := ⟨rfl,rfl,rfl,rfl⟩

theorem suppressed_lookup (started : Bool) (next : Next) (prior e : Fault) (s : State) :
    let p := Producer.object ⟨started,next,.getterError e⟩
    let done := (CleanupFor p).close (.raised prior) s
    done.1 = .raised prior ∧ done.2.trace = s.trace ++ [.getReturn] ∧
    done.2.returns = s.returns := ⟨rfl,rfl,rfl⟩

theorem handler_difference (started : Bool) (next : Next) (e : Fault) (s : State)
    (label slot) :
    let p := Producer.object ⟨started,next,.getterError e⟩
    (CleanupFor p).close (.stop label slot) s = (.raised e,s.emit .getReturn) ∧
    (CleanupFor p).close (.raised .custom) s = (.raised .custom,s.emit .getReturn) :=
  ⟨rfl,rfl⟩

theorem close_history (p : Producer) (e : Exit) (s : State) :
    ((CleanupFor p).close e s).2.observed = s.observed := by
  cases p with
  | throwing | protectedYield => rfl
  | object ob =>
    cases ob with
    | mk flag answer access =>
      cases access with
      | method increment result => cases increment <;> rfl
      | _ => rfl

theorem exact_body {p : Plan} {r pending} (ran : p.eval = some r)
    (closed : r.why = .closed pending) :
    ∃ value s, pull p.producer p.start = (.item value,s) ∧
      r.state.observed = s.observed ++ inspect (beforeBody value s) p.during := by
  obtain ⟨v,t,e,u,load,body,_,_,finish⟩ := closed_after_body ran closed
  have same := close_history p.producer pending u
  rw [finish] at same
  refine ⟨v,t,load,?_⟩
  change r.state.observed = u.observed at same
  rw [same]
  dsimp only [doBody] at body
  split at body <;> cases body <;> rfl

end JsProof.Test262.ForOf.Close
