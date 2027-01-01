import FlowCallbackRecover

/-!
For each of the eleven methods, Flow has exactly the same observable
normal, TypeError and thrown-value executions as the shared Test262
model supplied with Flow primitive operations. A RangeError without a
represented error object is outside the profile's completion type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (exit)
open Objects.ArrayCallback (Method Event)

variable {m : Module} {s t : World} {method : Method} {v : Val}
    {args : List Val} {r : Objects.Completion Val}

theorem recover (ran : Runs (system m) (execute m method v args) s (exit id r) t) :
    t = {s with heap := t.heap} ∧
    ∃ events : List Event, ∃ bound, ∀ n ≥ bound,
      Objects.ArrayCallback.Executes (opsFor m s n) s.heap (request method v args)
        ⟨r,t.heap,events⟩ := by
  unfold execute at ran
  obtain ⟨c,u,first,rest⟩ := Back.separate ran
  obtain ⟨same,a,prep⟩ := Back.prepare m s _ s.heap _ _ first
  cases c with
  | normal l =>
    rw [same] at rest
    obtain ⟨final,events,b,scan⟩ := Back.scan (l := l) (pr := l.start) (pos := 0)
      (count := l.length) (h := u.heap) rest (Nat.zero_add _)
    refine ⟨final,events,max a b,fun n large => ?_⟩
    have both := Nat.max_le.mp large
    exact .ready (prep n both.1) (scan n both.2)
  | typeError =>
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp rest
    cases Back.injective (u := .typeError) eq
    exact ⟨same,[],a,fun n large => .typeError (prep n large)⟩
  | throwValue e =>
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp rest
    cases Back.injective (u := .throwValue e) eq
    exact ⟨same,[],a,fun n large => .thrown (prep n large)⟩

theorem stable_trace (ran : Runs (system m) (execute m method v args) s (exit id r) t) :
    ∃ events : List Event, Replay (system m) m (request method v args) s events (exit id r) t ∧
      ∃ bound, ∀ n ≥ bound, ∀ count ≥ events.length,
        Objects.ArrayCallback.run (opsFor m s n) s.heap (request method v args) count =
          some ⟨r,t.heap,events⟩ := by
  obtain ⟨same,events,bound,all⟩ := recover ran
  refine ⟨events,?_,bound,fun n enough count room => ?_⟩
  · have log := (implements m s bound).replay (all bound (Nat.le_refl _))
    rw [same]
    exact log
  · exact Objects.ArrayCallback.run_iff.mpr ⟨all n enough,room⟩

theorem execute_iff :
    Runs (system m) (execute m method v args) s (exit id r) t ↔
      t.frames = s.frames ∧ t.receiver = s.receiver ∧
      ∃ operationFuel traceFuel events,
        Objects.ArrayCallback.run (opsFor m s operationFuel) s.heap
          (request method v args) traceFuel = some ⟨r,t.heap,events⟩ := by
  constructor
  · intro ran
    obtain ⟨same,ev,n,all⟩ := recover ran
    have frames := congrArg World.frames same
    have self := congrArg World.receiver same
    exact ⟨frames,self,n,ev.length,ev,
      Objects.ArrayCallback.run_iff.mpr ⟨all n (Nat.le_refl _),Nat.le_refl _⟩⟩
  · rintro ⟨frames,self,a,b,events,hit⟩
    have run := (agreement hit).2.1
    change Runs _ _ _ _ {s with heap := t.heap} at run
    rw [show {s with heap := t.heap} = t by cases t; cases s; cases frames; cases self; rfl] at run
    exact run

end JsProof.Flow.Callback
