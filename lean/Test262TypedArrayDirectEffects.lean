import Test262TypedArrayDirectWrite

/-! Characterize callback counts and post-conversion capacities
without inspecting input syntax or relying on any assertion message.
In particular, traversal through an ordinary prototype chain can end
at the original receiver, so it does not imply zero conversions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects

variable {S : Type} {c : Layout} {s t u : State S} {key : Key}
    {v receiver : Objects.Value} {n : Values.Number} {hook : Primitive S}
    {call : Calls S} {out : Outcome S Bool}

theorem SetAt.self (step : SetAt hook call c s key n v receiver out)
    (same : receiver = .object c.id) : ElementWrite hook c s n v out := by
  cases step with
  | same _ write => exact write
  | invalid ne _ | other ne _ _ => exact False.elim (ne same)

theorem SetAt.no_effect (step : SetAt hook call c s key n v receiver out)
    (different : receiver ≠ .object c.id) :
    out.2.heap.extra = s.heap.extra ∧ out.2.capacity = s.capacity ∧ out.2.bytes = s.bytes := by
  cases step with
  | same eq _ => exact False.elim (different eq)
  | invalid => exact ⟨rfl,rfl,rfl⟩
  | other _ _ effect =>
    cases effect with
    | data data => cases data <;> exact ⟨rfl,rfl,rfl⟩

theorem ElementWrite.effect (step : ElementWrite hook c s n v (.normal true,t))
    (actual : convert hook c s v = some (.normal x,u)) : Mutation c u n x t := by
  obtain ⟨_,w,d,cast,wrote⟩ := successful step
  have eq := Option.some.inj ((convert_iff.mpr cast).symm.trans actual)
  cases eq;exact wrote

end JsProof.Test262.TypedArrayWrite

namespace JsProof.Test262.TypedArrayDirectWrite
open Objects TypedArrays
open TypedArrayStates (target targetId)

theorem Forward.calls_exact {p : Forward} (ok : p.Passed little) :
    p.calls = if p.receiver.value = target then 1 else 0 := by
  obtain ⟨_,t,⟨_,_,_,step⟩,observed,_⟩ := ok
  rw [← observed]
  by_cases same : p.receiver.value = target
  · rw [ite_eq_left same]
    let original := empty .int32 p.count p.receiver.heap
    let cast := {original with heap := {original.heap with extra := 1}}
    have actual : TypedArrayWrite.convert (counter p.returned) (layout .int32 p.count little)
        original (.object 2) = some (.normal (.number (.ofNat p.returned)),cast) := rfl
    have wrote := (step.self same).effect actual
    rw [wrote.frame.2.1]
  · rw [ite_eq_right same]
    exact (step.no_effect same).1

theorem Growth.lengths {p : Growth} (ok : p.Passed little) :
    p.before = p.initial ∧ p.after = p.request := by
  obtain ⟨ready,t,⟨_,_,_,step⟩,seen⟩ := ok
  have before := ready.2.2.2
  rw [tracked] at before
  obtain ⟨ran,_,resized,_⟩ := p.coerced ready
  have actual : TypedArrayWrite.convert p.coerce (track little) p.start (.object 2) =
      some (.normal (.number (.ofNat p.returned)),p.resized p.start) := by
    rw [TypedArrayWrite.convert,show TypedArrayWrite.raw p.coerce p.start (.object 2) =
      some (.normal (.number (.ofNat p.returned)),p.resized p.start) from ran]
    rfl
  have wrote := (step.self rfl).effect actual
  have after : ((track little).record t).length = some p.after := seen.1
  rw [wrote.record,TypedArrayWrite.Layout.record,resized] at after
  change (tracking.record (.live p.request)).length = _ at after
  rw [tracked] at after
  exact ⟨Option.some.inj before.symm,Option.some.inj after.symm⟩

end JsProof.Test262.TypedArrayDirectWrite
