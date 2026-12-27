import ObjectStringDispatchEffects
import ObjectStringReplacePath

/-! Frame and trace relations survive the entire replacement fallback,
including early failure of either input conversion, template conversion,
callback invocation, or conversion of a callback return value. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
variable {S : Type} {ops : Ops S} {R : Heap S → Heap S → Prop}
  {h : Heap S} {j : Functional.Job} {out : Functional.Trace S}

theorem Tracks.applied (law : Tracks ops R) (proof : Functional.Applied ops j h i result) :
    R h result.2 := by
  cases proof with
  | thrown called | invalid called => exact law.invoke called
  | returned called cast => exact law.compose (law.invoke called) (law.coerced cast)

theorem Tracks.built (law : Tracks ops R)
    (proof : Functional.Built ops j h pre cursor is out) : R h out.heap := by
  induction proof with
  | done => exact law.same _
  | invalid applied | thrown applied => exact law.applied applied
  | step applied _ _ ih => exact law.compose (law.applied applied) ih

theorem Tracks.converted (law : Tracks ops R)
    (proof : Replacement.Converted ops h v next out)
    (following : ∀ s t, next s t out → R t out.heap) : R h out.heap := by
  cases proof with
  | typeError cast | thrown cast => exact law.coerced cast
  | value cast more => exact law.compose (law.coerced cast) (following _ _ more)

theorem Tracks.selected (law : Tracks ops R)
    (proof : Replacement.Selected ops m v s q h out) : R h out.heap := by
  rw [Replacement.Selected] at proof
  split at proof
  next =>
    obtain ⟨_,_,steps⟩ := proof.effects
    exact law.built steps
  next =>
    apply law.converted proof
    rintro _ _ ⟨_,_,_,rfl⟩
    exact law.same _

theorem Tracks.fallback (law : Tracks ops R)
    (proof : Replacement.Fallback ops r h out) : R h out.heap :=
  law.converted proof fun _ _ first => law.converted first fun _ _ => law.selected

theorem Protocol.Preserves.dispatched (law : Protocol.Preserves lib R)
    (proof : Replacement.Dispatched ed lib r h out) : R h out.heap := by
  obtain ⟨_,miss,rest⟩ := proof
  exact law.compose (law.executed miss) (law.toStrings.fallback rest)

end JsProof.Objects.Strings
