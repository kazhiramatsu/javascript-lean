import Test262TypedArrayUpdateDetachEffect

/-! Once detached, the suffix may still fail conversion and catch
the exception. Every successfully checked suffix leaves the entire
post-detachment state untouched, including the marker and byte store. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdateDetach
open Objects
open TypedArrayWrite (State Layout ElementWrite)
open TypedArrayUpdate (abrupt Trace Transition Invoked)

variable {S : Type} {c : Layout} {s t : State S}

theorem no_store (detached : s.capacity = .detached)
    (step : ElementWrite abrupt c s n v (answer,t)) : t = s := by
  cases step with
  | done cast effect =>
    cases TypedArrayUpdate.converted_keeps cast
    cases effect with
    | invalid => rfl
    | hit valid _ =>
      obtain ⟨_,live,_,_⟩ := valid.fits
      rw [Layout.record,detached] at live
      cases live
  | typeError cast | thrown cast => exact TypedArrayUpdate.converted_keeps cast

theorem no_write (detached : s.capacity = .detached)
    (step : Invoked c s key slot event result t) : t = s := by
  cases step with
  | set invoke =>
    obtain ⟨n,_,act⟩ := TypedArrayWrite.indexed_iff.mp (invoke (fun _ _ _ h => (.typeError,h)))
    exact no_store detached (act.self rfl)
  | define _ _ invoke =>
    obtain ⟨n,tag,_⟩ := TypedArrayWrite.define_iff.mp invoke
    rw [TypedArrayWrite.define_detached detached tag] at invoke
    cases invoke;rfl

theorem no_step (detached : s.capacity = .detached)
    (step : Transition c s slot op t saved) : t = s := by
  cases step with
  | read | capture | field => rfl
  | edit effect => exact no_write detached effect

theorem unchanged (detached : s.capacity = .detached)
    (trace : Trace c s slot ops t saved) : t = s := by
  induction trace with
  | nil => rfl
  | next front _ ih =>
    have same := no_step detached front
    cases same;exact ih detached

end JsProof.Test262.TypedArrayUpdateDetach
