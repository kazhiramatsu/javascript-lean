import FlowUpdates

/-! Cancel an already proved prefix of a deterministic execution. The
remainder uses the post-state of the prefix, including on abrupt exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Runs

variable {A B : Type} {sys : Machine} {s u t : World} {p : Action A}
  {k : A → Action B} {v : A} {out : Exit B} {err : Abrupt}

theorem after_value (step : Runs sys p s (.ok v) u) :
    Runs sys (Act.bind p k) s out t ↔ Runs sys (k v) u out t := by
  constructor
  · intro ran
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,rfl⟩ := step.deterministic first
    exact last
  · exact step.thenDo

theorem after_error (step : Runs sys p s (.error err) u) :
    Runs sys (Act.bind p k) s out t ↔ .error err = out ∧ u = t := by
  constructor
  · intro ran
    exact (Runs.aborted (k := k) step).deterministic ran
  · rintro ⟨rfl,rfl⟩
    exact step.aborted

end JsProof.Flow.Runs
