import Test262ArgumentCalls
import FlowAsyncParamsDeliver

/-! A function frame preserves the saved argument list while suspended.
    The queue component sees the promise state, never the call counter
    or the generator's status. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)


structure State where
  count : Nat
  stage : Status := .completed
  jobs : AsyncParamsComposition.Frame := {}

abbrev Code := Flow.Plan State Unit (List Turn)

def port : Flow.Component AsyncParamsComposition.Frame Unit (List Turn) State Unit (List Turn) where
  view s := s.jobs
  put s jobs := {s with jobs}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := id
  pack := id
  unpack := some
  roundtrip _ := rfl

def expand (q : Unit) := port.lift id (AsyncParamsComposition.expansion q)
abbrev machine := Flow.plain expand

theorem installed : port.Fits AsyncParamsComposition.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {A B : Type} {s t : State} {a : A} {x : Code A} {o : Option A}

theorem port_iff {part : AsyncParamsComposition.Code A} :
    Runs machine (port.lift id part) s a t ↔
      ∃ endJobs, Runs AsyncParamsComposition.machine part s.jobs a endJobs ∧
        t = {s with jobs := endJobs} := by
  rw [installed.iff id]
  constructor
  · rintro ⟨_,_,run,rfl,rfl⟩; exact ⟨_,run,rfl⟩
  · rintro ⟨_,run,rfl⟩; exact ⟨_,_,run,rfl,rfl⟩

def insist (ok : Bool) (x : Code A) : Code A :=
  if ok then x else .blocked "argument observation failed"

theorem insist_iff {ok : Bool} :
    Runs machine (insist ok x) s a t ↔ ok = true ∧ Runs machine x s a t := by
  cases ok
  · constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  · exact ⟨fun ran => ⟨rfl,ran⟩,And.right⟩

def Read (x : Code A) (o : Option A) : Prop :=
  ∀ {s a t}, Runs machine x s a t ↔ o = some a ∧ s = t

def fetch (o : Option A) : Code A :=
  .read fun _ => match o with
    | none => .blocked "missing call target or binding"
    | some v => .done v

theorem Read.fetch (o : Option A) : Read (fetch o) o := by
  intro s a t
  unfold ArgumentCallsComposition.fetch
  rw [Runs.read_iff]
  cases o with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some a => rw [Runs.done_iff,Option.some.injEq]

theorem Read.done : Read (.done a) (some a) := by
  intro s v t
  rw [Runs.done_iff,Option.some.injEq]

theorem Read.bind {k : A → Code B} {f : A → Option B}
    (first : Read x o) (next : ∀ a, Read (k a) (f a)) :
    Read (x.bind k) (o >>= f) := by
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

theorem Read.follow {k : A → Code B} {b : B} (first : Read x o) :
    Runs machine (x.bind k) s b t ↔ ∃ a, o = some a ∧ Runs machine (k a) s b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,_,head,tail⟩
    obtain ⟨eq,rfl⟩ := first.mp head
    exact ⟨a,eq,tail⟩
  · rintro ⟨a,eq,tail⟩
    exact ⟨a,_,first.mpr ⟨eq,rfl⟩,tail⟩

end JsProof.Test262.ArgumentCallsComposition
