import FlowLinear

/-! Reading an optional operand is inert. A missing value blocks the
plan before its continuation, and a successful path consumes precisely
the supplied value. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear
variable {W A B : Type} {sys : System W Empty Empty} {s t : W}
  {value : Option A} {k : A → Code W B} {a : A} {b : B}

theorem fetch_runs :
    Runs sys (fetch value k) s b t ↔
      ∃ arg, value = some arg ∧ Runs sys (k arg) s b t := by
  cases value with
  | none =>
    constructor
    · intro blocked; cases blocked
    · rintro ⟨_,bad,_⟩; cases bad
  | some v =>
    rw [fetch]
    constructor
    · exact fun run => ⟨v,rfl,run⟩
    · rintro ⟨_,eq,ran⟩; cases eq; exact ran

theorem fetch_done :
    Runs sys (fetch value .done) s a t ↔ value = some a ∧ s = t := by
  rw [fetch_runs]
  constructor
  · rintro ⟨_,eq,ran⟩; cases ran; exact ⟨eq,rfl⟩
  · rintro ⟨eq,rfl⟩; exact ⟨_,eq,.done⟩

end JsProof.Flow.Linear
