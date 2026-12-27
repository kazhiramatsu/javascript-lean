import Test262TypedArrayUpdateStep
import Test262TypedArrayDirectEffects

/-! The compact proof still protects all ordinary heap entries and
all other backing blocks. Even an intercepted conversion exception
does not let the source mutate unrelated state in this fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects
open TypedArrayWrite (Layout State ElementWrite Converted DefineAt)

variable {S : Type} {c : Layout} {s t u : State S}

def Preserves (c : Layout) (s t : State S) :=
  t.capacity = s.capacity ∧ t.heap = s.heap ∧
    ∀ id j, id ≠ c.view.buffer → t.bytes id j = s.bytes id j

theorem Preserves.refl : Preserves c s s := ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem Preserves.trans (one : Preserves c s t) (two : Preserves c t u) : Preserves c s u :=
  ⟨two.1.trans one.1,two.2.1.trans one.2.1,
    fun id i ne => (two.2.2 id i ne).trans (one.2.2 id i ne)⟩

theorem raw_keeps (ok : TypedArrayWrite.raw abrupt s v = some (answer,t)) : t = s := by
  cases v with
  | primitive | symbol => cases ok;rfl
  | object id =>
    rw [TypedArrayWrite.raw,abrupt] at ok
    split at ok <;> cases ok <;> rfl

theorem converted_keeps (ok : Converted abrupt c s v (answer,t)) : t = s := by
  cases ok with
  | scalar step _ | typeError step | thrown step => exact raw_keeps step

theorem element_preserves (step : ElementWrite abrupt c s n v (answer,t)) : Preserves c s t := by
  cases step with
  | done cast mutation =>
    cases converted_keeps cast
    exact mutation.frame
  | typeError cast | thrown cast =>
    cases converted_keeps cast
    exact .refl

theorem definition_preserves (step : DefineAt abrupt c s n d (answer,t)) : Preserves c s t := by
  cases step with
  | invalid | denied | empty => exact .refl
  | value _ _ _ assigned => exact element_preserves assigned

theorem Invoked.preserves (ok : Invoked c s key saved event answer t) : Preserves c s t := by
  cases ok with
  | set action =>
    obtain ⟨n,_,step⟩ := TypedArrayWrite.indexed_iff.mp (action (fun _ _ _ h => (.typeError,h)))
    exact element_preserves (step.self rfl)
  | define _ _ action =>
    obtain ⟨n,_,step⟩ := TypedArrayWrite.define_iff.mp action
    exact definition_preserves step

theorem Transition.preserves (ok : Transition c s slot op t saved) : Preserves c s t := by
  cases ok with
  | read | capture | field => exact .refl
  | edit invoked => exact invoked.preserves

theorem Trace.preserves (ok : Trace c s slot ops t saved) : Preserves c s t := by
  induction ok with
  | nil => exact .refl
  | next now _ ih => exact now.preserves.trans ih

end JsProof.Test262.TypedArrayUpdate
