import FlowAsyncYieldStarSubmit

/-! Acquisition overwrites the whole data store. The initial value of
    every field, including the iterator binding, is irrelevant to launch.
    Snapshot the event log after issuing the first request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


def opening (p : AsyncYieldStar.Program) (r : Round) (more : List Round) : Code Commands :=
  demand (r.request.method = .next) <|
    demand (p.setup.heap.extra.events.length = p.initialSize) <|
      data fun d =>
        store {d with heap := AsyncYieldStar.emit p.setup.heap {name := p.body.before}} <|
          (iterator p.setup).bind fun binding =>
            data fun x => store {heap := x.heap,binding} <|
              (submit p 0 r more).bind fun ops =>
                demand (p.calls = 1) <| data fun next => store next.note (.done ops)

def initial (p : AsyncYieldStar.Program) : Code Commands :=
  fetch (AsyncDelegate.select p.form) fun selection =>
    demand (selection = p.form.selection) <|
      match p.rounds with
      | [] => .blocked "missing first generator request"
      | r :: more => opening p r more

variable {m : System} {p : AsyncYieldStar.Program} {d : Data}

theorem initial_exact : Yields m (initial p) d (AsyncYieldStar.initial p) := by
  unfold initial AsyncYieldStar.initial
  apply Yields.fetch
  intro selected
  apply Yields.demand
  intro picked
  cases p.rounds with
  | nil => exact Yields.fail
  | cons r more =>
    dsimp only [opening]
    apply Yields.demand
    intro requested
    apply Yields.demand
    intro size
    apply Yields.data
    apply Yields.store
    apply Touches.continueWith (iterator_exact _)
    intro b h
    apply Yields.data
    apply Yields.store
    apply Yields.bind (submit_exact _ _ _)
    intro ops next
    apply Yields.demand
    intro count
    apply Yields.data
    exact Yields.store Yields.done

theorem seed_independent {x y : Data} {q : Tasks} {ops : Commands} {t : World} :
    Runs m (initial p) ⟨x,q⟩ ops t ↔ Runs m (initial p) ⟨y,q⟩ ops t :=
  initial_exact.trans initial_exact.symm

end JsProof.Test262.AsyncYieldStarComposition
