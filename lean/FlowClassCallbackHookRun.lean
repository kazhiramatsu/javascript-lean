import FlowClassCallbackHookStep

/-! Lift pointwise hook replacement to the entire shared algorithm.
    Abrupt completions leave the remaining scan unexecuted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Callback.Replacement
variable {W Q P A B : Type} {left : System W Q Reply} {right : System W P Reply}
variable {x : Effects W Q} {y : Effects W P}

theorem Hooks.consume (ok : Hooks left right x y) (q p k slot) :
    Same left right (Algorithm.consume x q p k slot) (Algorithm.consume y q p k slot) := by
  cases slot with
  | error => exact Same.done _
  | ok found =>
    cases found with
    | none => exact Same.done _
    | some v => exact ok.present q p k v

theorem Hooks.tick (ok : Hooks left right x y) (q p k) :
    Same left right (Algorithm.tick x q p k) (Algorithm.tick y q p k) := by
  apply (ok.probe q k).bind
  intro slot
  apply (ok.observe q p k slot).bind
  exact fun _ => ok.consume q p k slot

theorem Hooks.scan (ok : Hooks left right x y) (q p pos fuel) :
    Same left right (Algorithm.scan x q p pos fuel) (Algorithm.scan y q p pos fuel) := by
  induction fuel generalizing p pos with
  | zero =>
    rw [Algorithm.scan,Algorithm.scan,Algorithm.complete.eq_def,Algorithm.complete.eq_def]
    cases q.finish p <;> exact Same.done _
  | succ n ih =>
    rw [Algorithm.scan,Algorithm.scan]
    apply (ok.tick q p (q.index pos)).chain
    intro c
    cases c with
    | stop => exact Same.done _
    | more next => exact ih next (pos+1)

theorem Hooks.execute (ok : Hooks left right x y) (r) :
    Same left right (Algorithm.execute x r) (Algorithm.execute y r) := by
  apply (ok.prepare r).chain
  exact fun q => ok.scan q q.start 0 q.length

def monitor {S : Type} (hooks : Effects (Profile.State S) Q)
    (r : Profile.Input) (limit : Nat) :
    Plan (Profile.State S) Q Reply (Objects.Completion Val) :=
  .read fun s => (Algorithm.execute hooks r).bind fun out =>
    .read fun t =>
      if t.log.length ≤ limit + s.log.length then
        match Observation.record out with
        | some c => .done c
        | none => .blocked "unrepresentable callback completion"
      else .blocked "profile trace budget"

theorem Hooks.monitor {S : Type} {x : Effects (Profile.State S) Q}
    {left : System (Profile.State S) Q Reply} {ops : Objects.ArrayCallback.Ops S}
    (ok : Hooks left (Profile.machine ops) x (Profile.hooks ops)) (r limit) :
    Same left (Profile.machine ops) (monitor x r limit) (Profile.bounded ops r limit) := by
  apply Same.read
  intro s
  apply (ok.execute r).bind
  intro out
  apply Same.read
  intro t
  by_cases room : t.log.length ≤ limit + s.log.length
  · rw [ite_eq_left room,ite_eq_left room]
    cases Observation.record out with
    | none => exact Same.blocked _
    | some => exact Same.done _
  rw [ite_eq_right room,ite_eq_right room]
  exact Same.blocked _

end JsProof.Flow.Callback.Replacement
