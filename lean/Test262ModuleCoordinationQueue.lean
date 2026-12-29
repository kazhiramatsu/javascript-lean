import Test262ModuleFrontier
import Test262AsyncPromise
import Test262Reflexivity

/-!
Projected promise queue for the three reads separated by two awaits.
Only jobs affecting the reads, the module's completion or the final
observer are retained. Capabilities with no subscriber and no visible
result are omitted. The fulfilled payloads are all undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ModuleCoordination

inductive Job where
  | wake | first | resume | waitThird | complete | read | adopt | forward | finish | verify
  deriving Repr, DecidableEq

abbrev Queue := Async.State Job

-- Stable handles for done, first, second, third and the internal promises.
inductive Signal where
  | done | first | second | third | afterFirst | afterThird | execution | tick | inner
  deriving DecidableEq

def Signal.id : Signal → Nat
  | .done => 0 | .first => 1 | .second => 2 | .third => 3 | .afterFirst => 4
  | .afterThird => 5 | .execution => 6 | .tick => 7 | .inner => 8

def unit := Async.Outcome.fulfilled (.scalar .undef)

def thenJob (q : Queue) (s : Signal) (j : Job) := q.subscribe s.id j
def resolve (q : Queue) (s : Signal) := q.settle s.id unit

structure State where
  promises : Queue
  phase : ModuleSync.Phase
  probes : List ModuleSync.Phase
  published : Bool := false
  verified : Bool := false
  deriving Repr

-- The importing observer performs the first read synchronously.
-- Module execution is then suspended on Promise.resolve().
def initial : Option State := do
  let q := ({} : Queue).alloc.alloc.alloc.alloc.alloc.alloc.alloc.alloc
  let q ← thenJob q .first .first
  let q ← thenJob q .afterFirst .waitThird
  let q ← thenJob q .afterThird .finish
  let q ← thenJob q .execution .complete
  let q ← resolve q .tick
  let q ← thenJob q .tick .wake
  return {promises := q, phase := .asynchronous, probes := [.evaluating]}

def advance (s : State) (job : Job) : Option State := do
  let q := s.promises
  match job with
  | .wake =>
    let q ← resolve q .first
    return {s with promises := ← thenJob q .second .resume}
  | .first =>
    -- The second read is inside this callback. resolveSecond precedes
    -- fulfillment of the callback's result promise.
    let q ← resolve q .second
    return {s with promises := ← resolve q .afterFirst, probes := s.probes ++ [s.phase]}
  | .resume =>
    let q ← resolve q .third
    return {s with promises := ← resolve q .execution, published := true}
  | .waitThird =>
    -- The callback returns the native promise created by third.then.
    -- Resolving its result promise queues PromiseResolveThenableJob.
    let q ← thenJob q.alloc .third .read
    return {s with promises := {q with queue := q.queue ++ [(.adopt,unit)]}}
  | .complete =>
    guard s.published
    return {s with promises := ← thenJob q .done .verify, phase := .evaluated true}
  | .read =>
    return {s with promises := ← resolve q .inner, probes := s.probes ++ [s.phase]}
  | .adopt => return {s with promises := ← thenJob q .inner .forward}
  | .forward => return {s with promises := ← resolve q .afterThird}
  | .finish => return {s with promises := ← resolve q .done}
  | .verify => return {s with verified := true}

def resume (s : State) (job : Job) : Option State := do
  let (j,r)::rest := s.promises.queue | none
  guard (j == job && r == unit)
  advance {s with promises := {s.promises with queue := rest}} j

def path : List Job :=
  [.wake,.first,.resume,.waitThird,.complete,.read,.adopt,.forward,.finish,.verify]

def report (s : State) : Option (List ModuleSync.Phase) := do
  guard (s.promises.queue.isEmpty && s.promises.unhandled.isEmpty && s.verified)
  return s.probes

def schedule := do
  let s ← initial
  report (← path.foldlM resume s)

def points : List ModuleSync.Phase := [.evaluating,.asynchronous,.evaluated true]

theorem order : schedule = some points := by kernel_rfl

inductive Runs : State → List Job → State → Prop where
  | done : Runs s [] s
  | step : resume s j = some t → Runs t jobs u → Runs s (j :: jobs) u

theorem ran {s jobs t} (ok : List.foldlM resume s jobs = some t) : Runs s jobs t := by
  induction jobs generalizing s with
  | nil => cases ok; exact .done
  | cons j rest ih =>
    rw [List.foldlM_cons] at ok
    cases h : resume s j with
    | none => rw [h] at ok; contradiction
    | some v => rw [h] at ok; exact .step h (ih ok)

theorem execution : ∃ s t, initial = some s ∧ Runs s path t ∧ report t = some points := by
  have h := order
  unfold schedule at h
  cases first : initial with
  | none => rw [first] at h; contradiction
  | some s =>
    rw [first] at h
    change (path.foldlM resume s >>= report) = some points at h
    cases last : path.foldlM resume s with
    | none => rw [last] at h; contradiction
    | some t => rw [last] at h; exact ⟨s,t,rfl,ran last,h⟩

end JsProof.Test262.ModuleCoordination
