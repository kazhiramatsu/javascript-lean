import FlowClassRegExpAttemptMethod

/-! The reference assertion assumes both intrinsic names are available.
    Check those read-only obligations before running the dynamic test itself. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpAttempt.AttemptFlow
open Objects
open Values (Text)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpCursor (Context Method)
open RegExpCursor.CursorFlow (methods models)
open RegExpMatch.AccessFlow (check check_effect checked)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open Flow.Effect (Implements)

def preflight (c : Context) (s : Text) : Code Unit :=
  ((check (Method.test.lookup c.id)).bind fun _ =>
    expectTrue (Strings.allowed s)).bind fun _ =>
      check (Method.exec.lookup c.id)

theorem prepared (c s h) : Confirms h (preflight c s)
    ((Method.test.lookup c.id).check h && Strings.allowed s && (Method.exec.lookup c.id).check h) :=
  ((check_effect ..).conj (Confirms.test ..)).conj (check_effect ..)

def assertion (u : Bool) (c : Context) (s : Text) (expected : Bool) : Code Unit :=
  (preflight c s).bind fun _ =>
    (probe u c s).bind fun
    | .normal b => expectTrue (decide (b = expected))
    | _ => .blocked "abrupt RegExp.test"

theorem assertion_iff {u c h s yes t} :
    Runs machine (assertion u c s yes) h () t ↔ Tested u c h s yes t := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ready,more⟩
    obtain ⟨valid,rfl⟩ := (prepared ..).run.mp ready
    obtain ⟨first,key⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨method,size⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨out,_,called,compared⟩ := Runs.bind_iff.mp more
    cases out with
    | normal bit =>
      obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp compared
      cases of_decide_eq_true same
      have allowed := Strings.allowed_iff.mp size
      have lookup := checked.mp key
      exact ⟨checked.mp method,allowed,lookup,(probe_iff ..).mp called,(executed allowed lookup).mp called⟩
    | typeError | throwValue => cases compared
  intro hit
  have ok := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨checked.mpr hit.method,Strings.allowed_iff.mpr hit.valid⟩,checked.mpr hit.lookup⟩
  exact ⟨_,_,(prepared ..).run.mpr ⟨ok,rfl⟩,.bind ((probe_iff ..).mpr hit.called)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

theorem exact_test {u c h s yes t} :
    Runs machine (assertion u c s yes) h () t ↔ assertTest u c h s yes = some t := by
  rw [assertion_iff]
  refine ⟨fun hit => ?_,tested⟩
  obtain ⟨a,ran,rfl⟩ := hit.intrinsic
  rw [assertTest,checked.mpr hit.method,Strings.allowed_iff.mpr hit.valid,checked.mpr hit.lookup,
    ite_eq_left (by decide : (true && true && true) = true),exec_iff.mpr ran]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  exact ite_eq_left rfl

end JsProof.Test262.RegExpAttempt.AttemptFlow
