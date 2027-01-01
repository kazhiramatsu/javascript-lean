import FlowAsyncReturnedLaunch

/-! Invocation logs the handler and its arity, increments the counter
    before entering the closure and resolves a new promise. Adoption
    of that promise remains asynchronous. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethodComposition (Small Changes attempt attempt_exact)
open AsyncReturned (functionResult)

def invoke (fn : Closure) : Code Async.Value :=
  (value (some (fn.body.local fn.parent (fn.parent.identity + 1)))).bind fun frame =>
    match fn.body.projection with
    | .parameter => .done (.scalar fn.parent.x)
    | .sameArguments => .done (.scalar (.flag (fn.parent.identity == frame.identity)))
    | .newTarget => .done (match frame.newTarget with
        | none => .scalar .undef
        | some id => .object id)

def returning (cap : Pair) (v : Async.Value) : Small Unit :=
  .read fun s => .write s.allocate <|
    (attempt s.fresh (.fulfilled v)).bind fun _ =>
      attempt cap (.fulfilled (.promise s.fresh.dest))

def enter (cap : Pair) (input : Async.Outcome) (k : Code Unit) : Code Unit :=
  .read fun s => .write (s.withWorld (s.world.log (.handler cap.dest input))) <|
    .read fun t => .write (t.withWorld (t.world.log (.argumentCount 1))) k

def call (cap : Pair) (fn : Closure) : Code Unit :=
  enter cap functionResult <|
    .read fun s => .write {s with count := s.count + 1} <|
      (invoke fn).bind fun v => promises.lift id (returning cap v)

variable {m : System}

theorem invoke_exact (fn : Closure) : Reads m (invoke fn) (some fn.invoke) := by
  intro s v t
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨frame,u,read,exit⟩
    obtain ⟨eq,rfl⟩ := (Reads.value _).mp read
    cases eq
    unfold Closure.invoke Body.invoke
    cases got : fn.body.projection <;> rw [got] at exit <;> exact Reads.done.mp exit
  · intro eq
    refine ⟨_,_,(Reads.value _).mpr ⟨rfl,rfl⟩,?_⟩
    unfold Closure.invoke Body.invoke at eq
    cases got : fn.body.projection <;> rw [got] at eq <;> exact Reads.done.mpr eq

theorem returning_exact (s : World) (cap : Pair) (v : Async.Value) :
    Changes (returning cap v) s (do
      let t ← s.allocate.attempt s.fresh (.fulfilled v)
      t.attempt cap (.fulfilled (.promise s.fresh.dest))) := by
  apply Changes.read
  apply Changes.write
  apply Changes.thenDo (attempt_exact _ _ _)
  exact fun _ => attempt_exact _ _ _

theorem enter_exact {cap : Pair} {input : Async.Outcome} {k : Code Unit}
    {s : State} {result : Option State}
    (exec : Steps m k
      (s.withWorld ((s.world.log (.handler cap.dest input)).log (.argumentCount 1))) result) :
    Steps m (enter cap input k) s result :=
  Steps.read (Steps.write (Steps.read (Steps.write exec)))

theorem return_exact (s : State) (cap : Pair) (v : Async.Value) :
    Steps m (promises.lift id (returning cap v)) s (s.returnPromise cap v) := by
  have lifted := @Steps.native m s (returning cap v) _ (returning_exact s.world cap v)
  intro t
  rw [lifted]
  dsimp only [State.returnPromise]
  cases s.world.allocate.attempt s.world.fresh (.fulfilled v) <;> rfl

theorem call_exact (s : State) (cap : Pair) (fn : Closure) :
    Steps m (call cap fn) s (s.call cap fn) := by
  apply enter_exact
  apply Steps.read
  apply Steps.write
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,run,next⟩
    obtain ⟨eq,rfl⟩ := (invoke_exact _).mp run
    cases eq
    exact (return_exact _ _ _).mp next
  · intro ok
    exact ⟨_,_,(invoke_exact _).mpr ⟨rfl,rfl⟩,(return_exact _ _ _).mpr ok⟩

theorem counted {s t : State} {cap : Pair} {fn : Closure}
    (run : Runs m (call cap fn) s () t) : t.count = s.count+1 ∧ t.result = s.result :=
  AsyncReturned.incremented ((call_exact _ _ _).mp run)

end JsProof.Test262.AsyncReturnedComposition
