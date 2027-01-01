import FlowAsyncReturnedInvoke

/-! The two callback assertions stop at the first mismatch. Preserve
    the emitted reports, even when resolving the observer's result gives
    the downstream promise a rejection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethodComposition (Small Gives attempt attempt_exact failure fits)

def observe : Verdict → Small Async.Outcome
  | .badValue => failure
  | .badCount => .read fun w => .write (w.check true) failure
  | .passed => .read fun w => .write (w.check true) <|
      .read fun t => .write (t.check true) (.done Async.unitResult)

def complete (v : Async.Value) : Code Unit :=
  .read fun s => .write {s with result := some v} (.done ())

def record (cap : Pair) (v : Async.Value) (verdict : Verdict) : Code Unit :=
  enter cap (.fulfilled v) <|
    (promises.lift id (observe verdict)).bind fun out =>
      (promises.lift id (attempt cap out)).bind fun _ => complete v

theorem observe_exact (w : World) (d : Verdict) :
    Gives (observe d) w (some (AsyncReturned.observe w d)) := by
  cases d with
  | badValue => exact Gives.read (Gives.write Gives.done)
  | badCount | passed =>
    exact Gives.read (Gives.write (Gives.read (Gives.write Gives.done)))

theorem record_exact (m : System) (s : State) (cap : Pair) (v : Async.Value) (d : Verdict) :
    Steps m (record cap v d) s (s.record cap v d) := by
  apply enter_exact
  let w := (s.world.log (.handler cap.dest (.fulfilled v))).log (.argumentCount 1)
  let u := s.withWorld w
  let out := AsyncReturned.observe w d
  let checked := u.withWorld out.2
  have finish : Steps m
      ((promises.lift id (attempt cap out.1)).bind fun _ => complete v) checked
      (s.record cap v d) := by
    dsimp only [State.record]
    apply Steps.world (attempt_exact _ _ _)
    exact fun _ => Steps.read (Steps.write Steps.done)
  intro t
  rw [Runs.bind_iff]
  have fit := fits promises m
  constructor
  · rintro ⟨_,_,head,next⟩
    obtain ⟨_,_,step,rfl,rfl⟩ := (fit.iff id).mp head
    have eq := Option.some.inj ((observe_exact w d).mp step)
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    cases a
    cases b
    exact finish.mp next
  · exact fun h => ⟨_,_,fit.forward id ((observe_exact w d).mpr rfl) rfl,finish.mpr h⟩

theorem recorded {m : System} {s t : State} {cap : Pair} {v : Async.Value} {d : Verdict}
    (run : Runs m (record cap v d) s () t) : t.count = s.count ∧ t.result = some v :=
  AsyncReturned.checked_value ((record_exact _ _ _ _ _).mp run)

end JsProof.Test262.AsyncReturnedComposition
