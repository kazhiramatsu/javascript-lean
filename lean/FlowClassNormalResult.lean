import FlowClassOrdinaryGet

/-! Project normal completions when a caller requires a returned value.
    An abrupt completion has no such projection. The underlying plan
    still exposes its exact completion and heap to other continuations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.NormalResult
variable {W Q R A : Type} {sys : System W Q R} {h t : W} {v : A}

def require (p : Plan W Q R (Objects.Completion A)) : Plan W Q R A :=
  p.bind fun
    | .normal x => .done x
    | _ => .blocked "expected a value"

theorem require_iff {p : Plan W Q R (Objects.Completion A)} :
    Runs sys (require p) h v t ↔ Runs sys p h (.normal v) t := by
  rw [require,Runs.bind_iff]
  constructor
  · rintro ⟨(x|_|e),u,call,next⟩ <;> cases next
    exact call
  intro ran
  exact ⟨.normal v,t,ran,.done⟩

end JsProof.Flow.NormalResult
