import Test262AsyncReturned
import FlowAsyncPromiseMethodMachine

/-! A client has an invocation counter and a recorded value in addition
    to the shared Promise world. Only client commands can change those
    two slots. Requests name the client whose queue is being drained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


abbrev Code := Flow.Plan State Client (List Job)
abbrev System := Flow.System State Client (List Job)

def promises : Flow.Component World Empty Empty State Client (List Job) where
  view s := s.world
  put s w := s.withWorld w
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

variable {A B : Type} {m : System} {s t : State} {x : Code A} {o : Option A}

def Reads (m : System) (x : Code A) (o : Option A) : Prop :=
  ∀ {s a t}, Runs m x s a t ↔ o = some a ∧ s = t

def value (o : Option A) : Code A :=
  .read fun _ => match o with
    | none => .blocked "unsupported returned function"
    | some v => .done v

theorem Reads.value (o : Option A) : Reads m (value o) o := by
  intro s a t
  unfold AsyncReturnedComposition.value
  rw [Runs.read_iff]
  cases o with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some a => rw [Runs.done_iff,Option.some.injEq]

theorem Reads.done {v : A} : Reads m (.done v) (some v) := by
  intro s a t
  rw [Runs.done_iff,Option.some.injEq]

theorem Reads.fail {why : String} : Reads (A := A) m (.blocked why) none := by
  intro s a t
  constructor
  · intro bad; cases bad
  · rintro ⟨bad,_⟩; cases bad

theorem Reads.bind {k : A → Code B} {f : A → Option B}
    (first : Reads m x o) (next : ∀ a, Reads m (k a) (f a)) :
    Reads m (x.bind k) (o >>= f) := by
  intro s b t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,u,head,tail⟩
    obtain ⟨eq,rfl⟩ := first.mp head
    rw [eq]
    exact (next a).mp tail
  · cases eq : o with
    | none => rintro ⟨bad,_⟩; cases bad
    | some a => exact fun h => ⟨_,_,first.mpr ⟨eq,rfl⟩,(next a).mpr h⟩

def Steps (m : System) (k : Code Unit) (s : State) (out : Option State) : Prop :=
  ∀ {t}, Runs m k s () t ↔ out = some t

variable {out : Option State} {k : Code Unit}

theorem Steps.done : Steps m (.done ()) s (some s) := by
  intro t
  rw [Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Steps.read {f : State → Code Unit} (body : Steps m (f s) s out) :
    Steps m (.read f) s out := fun {_} => Runs.read_iff.trans body

theorem Steps.write (body : Steps m k t out) : Steps m (.write t k) s out :=
  fun {_} => Runs.write_iff.trans body

theorem Steps.world {p : PromiseMethodComposition.Small Unit} {result : Option World}
    {f : World → Option State} (run : PromiseMethodComposition.Changes p s.world result)
    (rest : ∀ w, Steps m k (s.withWorld w) (f w)) :
    Steps m ((promises.lift id p).bind fun _ => k) s (result >>= f) := by
  intro t
  rw [Runs.bind_iff]
  have fit := PromiseMethodComposition.fits promises m
  constructor
  · rintro ⟨_,_,head,tail⟩
    obtain ⟨_,_,step,_,rfl⟩ := (fit.iff id).mp head
    rw [run.mp step]
    exact (rest _).mp tail
  · cases eq : result with
    | none => intro bad; cases bad
    | some w =>
      exact fun h => ⟨(),_,fit.forward id (run.mpr eq) rfl,(rest w).mpr h⟩

theorem Steps.native {p : PromiseMethodComposition.Small Unit} {result : Option World}
    (run : PromiseMethodComposition.Changes p s.world result) :
    Steps m (promises.lift id p) s (do return s.withWorld (← result)) := by
  intro t
  have fit := PromiseMethodComposition.fits promises m
  rw [fit.iff]
  constructor
  · rintro ⟨_,_,head,_,rfl⟩
    rw [run.mp head]
    rfl
  · cases eq : result with
    | none => intro bad; cases bad
    | some w =>
      intro h
      cases h
      exact ⟨(),_,run.mpr eq,rfl,rfl⟩

end JsProof.Test262.AsyncReturnedComposition
