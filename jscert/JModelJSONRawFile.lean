import JModelJSONRawCall

/-!
The raw JSON constructor rejects syntax separately from symbol conversion.
Loop inputs pair with every source pattern, preserving the literal pieces
on each side of every inserted string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRawFile
open Test262 Test262.JSONRaw

def Run : Test262.JSONRaw.Statement → Prop
  | .rejects a goal => JSONRawCall.Call initial a goal.reason
  | .loop values tests =>
    ∀ xs ∈ values, ∀ p ∈ tests, JSONRawCall.Call initial (p.fill xs) p.expected.reason

theorem run {s} : Run s ↔ Holds s := by
  cases s with
  | rejects => exact JSONRawCall.call
  | loop => exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => JSONRawCall.call

theorem symbol {h a} : JSONRawCall.Call h a .typeError ↔
    ∃ description, a = .symbol description := by
  constructor
  · intro h
    cases h with
    | abrupt cast =>
      cases cast with
      | symbol => exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩
    exact .abrupt .symbol

def Evidence (p : Test262.JSONRaw.Program) := ∀ x ∈ p, Run x

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  forall_congr' fun _ => forall_congr' fun _ => run

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONRaw.Pass strict src ↔ Accepted sys s JSONRaw.lexAll JSONRaw.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONRawFile
