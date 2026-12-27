import Test262AsyncPromiseResolveAssign

/-!
Job dispatch extends PromiseMethod for two explicit mutations. Late observation preserves the early return in any failed guard. A successful late warning therefore reports twice, first the warning and then the normal final notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod
open Async (bind_some)

def lateReport (msg : Values.Text) : List Command → List Command
  | [] => []
  | [c] => [.report (.literal (.text msg)),c]
  | c :: rest => c :: lateReport msg rest

-- The reader permits lateCallCount only as a zero-initialized cell.
-- Its only writer is the second own then method of one native promise.
-- A counter larger than one lies outside this single-call profile.
def watchLink (o : Inspection) (w : World) (cap : Pair) (link : Link) : Option Link := do
  let some msg := o.lateWarning | return link
  if o.handler ≠ cap then return link
  let .thenPair (.callback body) err := link | none
  let n ← w.read "lateCallCount"
  if n = number 0 then return link
  guard (decide (n = number 1))
  return .thenPair (.callback (lateReport msg body)) err

def lateBody (w : World) (dest id : Nat) : Option World := do
  guard (decide (w.read "lateCallCount" = some (number 0)))
  let t := (w.log (.dispatch dest (.promise id))).issue
  return t.bind "lateCallCount" (.value (number 1))

-- The intrinsic then has fetched the receiver's data constructor. Its
-- Symbol.species accessor throws the value bound to the stable variable
-- value. There is no allocation of a native result promise on this path.
def speciesBody (w : World) (dest id : Nat) : Option World :=
  let t := (w.log (.dispatch dest (.promise id))).issue
  t.invoke (w.pair dest) true (.read "value")

inductive Action where
  | regular (job : Job)
  | listener (cap : Pair) (result : Async.Outcome) (link : Link)
  | species (dest id : Nat)
  | counter (dest id : Nat)

-- The job carries the selected method and receiver. Neither lookup is
-- repeated here. A later method change cannot redirect a queued call.
def select (env : Hooks) (job : Job) : Action :=
  match job with
  | (.reaction cap link,r) => .listener cap r link
  | (.assimilate dest (.promise id) .builtin,.fulfilled (.scalar .undef)) =>
    if env.species = some id then .species dest id else .regular job
  | (.assimilate dest (.promise id) (.custom []),.fulfilled (.scalar .undef)) =>
    if env.late = some id then .counter dest id else .regular job
  | _ => .regular job

def applyAction (o : Inspection) (s : World) : Action → Option World
  | .regular job => handle s job
  | .listener cap r link => do reaction s cap r (← watchLink o s cap link)
  | .species dest id => speciesBody s dest id
  | .counter dest id => lateBody s dest id

def dispatch (c : Context) (s : World) (job : Job) :=
  applyAction c.inspect s (select c.hooks job)

def machine (c : Context) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,pop,dispatch c⟩

theorem step_effects {o : Inspection} {op : Action} {s t : World}
    (h : applyAction o s op = some t) : Segment s t := by
  cases op with
  | regular => exact Segment.job h
  | listener =>
    rw [applyAction] at h
    obtain ⟨_,_,h⟩ := bind_some h
    exact Segment.reaction h
  | species dest id =>
    let e := Event.dispatch dest (.promise id)
    exact ((Segment.log s e rfl (fun _ => rfl)).trans (Segment.issue _)).trans
      (Segment.invoke h)
  | counter dest id =>
    let e := Event.dispatch dest (.promise id)
    rw [applyAction,lateBody] at h
    obtain ⟨_,h⟩ := AsyncPromiseIter.guardSome h
    cases h
    exact (Segment.log s e rfl (fun _ => rfl)).trans (Segment.issue _)

theorem job_effects {c : Context} {s t : World} {job : Job}
    (h : dispatch c s job = some t) : Segment s t :=
  step_effects h

theorem species_throws (c : Context) (s : World) (dest id : Nat)
    (poison : c.hooks.species = some id) {reason : Async.Value}
    (read : s.read "value" = some reason) :
    let t := (s.log (.dispatch dest (.promise id))).issue
    dispatch c s (deferredJob dest (.promise id) .builtin) =
      t.attempt (s.pair dest) (.rejected reason) := by
  intro t
  change applyAction c.inspect s (if c.hooks.species = some id then .species dest id else _) = _
  rw [ite_eq_left poison]
  change t.invoke (s.pair dest) true (.read "value") = _
  have seen : t.read "value" = some reason := read
  rw [World.invoke,World.eval,seen]
  rfl

-- A concrete nonempty callback body wins over the late replacement,
-- even if the same receiver is now configured to increment the cell.
theorem retained_method (c : Context) (s : World) (dest id : Nat)
    (op : Call) (rest : List Call) :
    dispatch c s (deferredJob dest (.promise id) (.custom (op :: rest))) =
      calls (s.pair dest) (some (.promise id))
        (s.log (.dispatch dest (.promise id))).issue (op :: rest) := rfl

end JsProof.Test262.AsyncPromiseResolve
