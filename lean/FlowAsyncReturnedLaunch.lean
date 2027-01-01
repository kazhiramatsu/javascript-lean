import FlowAsyncReturnedFactory

/-! A private wrapper adds an inner capability before resolving the
    outer promise. Install all three links before any reaction runs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethodComposition (Small Changes attempt attempt_exact chain chain_exact fits)
open AsyncReturned (functionResult brandFailure links)

def begin (seed : Seed) : Small Unit :=
  .read fun s => .write s.allocate <|
    match seed with
    | .denied => attempt s.fresh brandFailure
    | .selected false _ => attempt s.fresh functionResult
    | .selected true _ =>
      .read fun outer => .write outer.allocate <|
        (attempt outer.fresh functionResult).bind fun _ =>
          attempt s.fresh (.fulfilled (.promise outer.fresh.dest))

def launch (seed : Seed) : Code Unit :=
  .write {world := seed.initial} <|
    (promises.lift id (begin seed)).bind fun _ =>
      (promises.lift id (chain 0 links)).bind fun _ => .done ()

theorem begin_exact (seed : Seed) : Changes (begin seed) seed.initial seed.begin := by
  apply Changes.read
  apply Changes.write
  cases seed with
  | denied => exact attempt_exact _ _ _
  | selected relay fn =>
    cases relay with
    | false => exact attempt_exact _ _ _
    | true =>
      apply Changes.read
      apply Changes.write
      unfold Seed.begin
      apply Changes.thenDo (attempt_exact _ _ _)
      exact fun _ => attempt_exact _ _ _

theorem launch_exact (m : System) (seed : Seed) (s : State) :
    Steps m (launch seed) s seed.launch := by
  apply Steps.write
  unfold Seed.launch
  apply Steps.world (begin_exact seed)
  intro w t
  rw [Runs.bind_iff]
  have fit := fits promises m
  constructor
  · rintro ⟨id,u,linked,done⟩
    obtain ⟨a,v,h,_,rfl⟩ := (fit.iff _).mp linked
    cases done
    rw [(chain_exact w 0 links).mp h]
    rfl
  · cases got : PromiseMethod.chain w 0 links with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨id,v⟩ := pair
      intro eq
      cases eq
      exact ⟨_,_,fit.forward _ ((chain_exact w 0 links).mpr got) rfl,.done⟩

theorem launch_effects {m : System} {seed : Seed} {s t : State}
    (run : Runs m (launch seed) s () t) : PromiseMethod.Segment seed.initial t.world :=
  AsyncReturned.launch_segment ((launch_exact _ _ _).mp run)

end JsProof.Test262.AsyncReturnedComposition
