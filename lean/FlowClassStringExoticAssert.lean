import FlowClassStringExoticProbe
import FlowClassStringExoticKey

/-! Compute the key before GetV. The temporary holder still passes
    a primitive receiver. A normal answer in the silent model is valid
    for every handler, so it cannot have depended on a getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

open Objects.Compound.Power (Engine)

def same (engine : Option Engine) (p : Setup) (q : Subscript) (want : Datum) : Code Unit :=
  (subscript engine q).bind fun name =>
    (get silent freshId (.string name) (receiver p.text p.construct) 3).bind fun result =>
      expectTrue (decide (result = .normal (.primitive want)))

theorem same_iff {q want t} {p : Setup} :
    Runs machine (same none p q want) p.after () t ↔
      (Assertion.same q want).Observed p ∧ t = p.after := by
  rw [same,Assertion.Observed,Runs.bind_iff]
  constructor
  · rintro ⟨name,_,key,last⟩
    obtain ⟨resolved,rfl⟩ := subscript_iff.mp key
    obtain ⟨reply,u,read,check⟩ := Runs.bind_iff.mp last
    obtain ⟨answer,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true answer
    have all := Flow.NoAccessors.read_iff.mp read
    obtain ⟨_,_,silent⟩ := all forbid
    have eq := Flow.NoAccessors.unchanged silent
    subst t
    exact ⟨⟨name,resolved,all⟩,rfl⟩
  rintro ⟨⟨name,resolved,all⟩,rfl⟩
  exact ⟨_,_,subscript_iff.mpr ⟨resolved,rfl⟩,.bind (Flow.NoAccessors.read_iff.mpr all)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

def row (engine : Option Engine) (p : Setup) : Assertion → Code Unit
  | .same q d => same engine p q d
  | .verify name w e c => validate p name w e c

theorem row_iff {p : Setup} {a t} (made : Created p.text) (stored : p.Stored) :
    Runs machine (row none p a) p.after () t ↔ a.Observed p ∧ t = p.after := by
  cases a with
  | same => exact same_iff
  | verify => exact validate_iff made stored

theorem engine_agrees {p : Setup} {q : Subscript} {f : Engine} (ok : q.assumes f) (d) :
    same (some f) p q d = same none p q d := by
  rw [same,same,subscript,subscript,agrees ok]

end JsProof.Test262.StringExotic.ExoticFlow
