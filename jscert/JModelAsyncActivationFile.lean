import JModelAsyncActivation

/-!
Combine the actual call prefix and promise history. No orphaned
rejection can pass through the local script rule.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Activation
open Test262
open AsyncActivation (Profile driver Verified Writes num)
open Flow.Linear (Cell)
open AsyncMachine (Ends)

variable {W : Type} {w : W} {p : AsyncActivation.Program} {strict : Bool} {profile : Profile}

def executes (w : W) (strict : Bool) (p : AsyncActivation.Program) :=
  ∃ c s t, Prefix w strict p c ∧ AsyncDriver.Path w (driver c) s c.jobs t

theorem executes_iff : executes w strict p ↔ (driver (p.client strict)).Passes := by
  constructor
  · rintro ⟨_,_,_,first,run⟩
    rw [prefix_iff.mp first]
    exact ⟨_,_,_,AsyncDriver.path_iff.mp run⟩
  · intro h
    obtain ⟨_,_,_,run⟩ := (AsyncDriver.executes_iff (w:=w)).mpr h
    obtain ⟨_,rfl,_,_⟩ := outcome run
    exact ⟨_,_,_,prefix_iff.mpr rfl,run⟩

theorem arguments {a : Writes} (ok : executes w strict (.arguments a)) :
    ∃ r t, Ends (Cell.right.embed (writes a)) (w,initial a strict) r (w,t) ∧
      r.log = [.writeIndex a.index,.checkParameter (num a.expectedParameter) a.expectedParameter,
        .writeParameter a.parameter,.checkIndex (some (num a.expectedIndex)) a.expectedIndex] ∧
      t.Bound (a.mapped strict) (num a.parameter) (num a.expectedIndex) := by
  obtain ⟨one,two⟩ := (AsyncActivation.argument_passes a strict).mp (executes_iff.mp ok)
  have prefixLog := a.prefix strict
  dsimp only at prefixLog
  rw [ite_eq_left one,one,two] at prefixLog
  exact ⟨a.invoke strict,_,AsyncMachine.preserved.mpr ⟨rfl,writes_iff.mpr ⟨rfl,rfl⟩⟩,
    prefixLog.1,prefixLog.2.1⟩

theorem verified : Verified profile strict p ↔
    p.profile = profile ∧ profile.admits strict = true ∧ executes w strict p :=
  ⟨fun h => ⟨h.role,h.mode,executes_iff.mpr h.executes⟩,
    fun h => ⟨h.1,h.2.1,executes_iff.mp h.2.2⟩⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {src : String} :
    AsyncActivation.Pass profile strict src ↔
      Accepted sys w AsyncActivation.lexAll AsyncActivation.parse strict src
        (fun p => p.profile = profile ∧ profile.admits strict = true ∧ executes w strict p) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => verified

end JsProof.JSCert.Registered.Activation
