import FlowClassRegExpAbruptSubject

/-! Method lookup precedes subject conversion. The exec lookup
    demanded on both paths by Ready is an extra read-only check on the
    direct exec path. It does not call a second method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpThrow.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpCursor (Context Method)
open RegExpMatch.AccessFlow (checked check_effect assign assigned assign_effect)
open StringCast (Fields Registry Initialized)
open StringCast.CastFlow (initialized_iff loadPlan loadPlan_iff models conversion)
open Values (Text)
variable {c : Context} {m : Method} {x : StringCast.Frame} {h t : World}
  {e v : V} {s : Text} {fs : Fields}

open Strings.Composition (text as_text)
open Flow.PatternActions (text_iff)

def convertInput (c : Context) (ms : Registry) (m : Method) (s : Text) : Code Unit :=
  (expectTrue (Strings.allowed s)).bind fun _ =>
    (Flow.PatternActions.text (hooks c ms m) (coercion c ms m) (text s)).bind fun
      | .normal _ => .done ()
      | _ => .blocked "expected a string literal"

theorem literal (c ms m s h) :
    Confirms h (convertInput c ms m s) (Strings.allowed s) := by
  rw [Confirms,convertInput,(Confirms.test ..).thenDo]
  cases ok : Strings.allowed s with
  | false => rfl
  | true =>
    have same := as_text (Strings.allowed_iff.mp ok) (coercion c ms m) h
    rw [sequence,Flow.Linear.effect_of_implements
      (text_iff (ops := coercion c ms m) (installed c ms m) (text s)),same]
    rfl

def inspect (c : Context) (ms : Registry) (m : Method) (v : V) (s : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.check (m.lookup c.id)).bind fun _ =>
    (convertInput c ms m s).bind fun _ =>
      (RegExpMatch.AccessFlow.check (Method.exec.lookup c.id)).bind fun _ =>
        (expectTrue (RegExpCore.supported c.code s)).bind fun _ =>
          RegExpMatch.AccessFlow.check ⟨c.id,RegExpExec.lastKey,v⟩

theorem inspect_iff :
    Runs machine (inspect c x.methods m v s) x.heap () t ↔ Ready c m x v s ∧ t = x.heap := by
  rw [inspect,((check_effect ..).conj ((literal ..).conj ((check_effect ..).conj
    ((Confirms.test ..).conj (check_effect ..))))).run]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro ok
    obtain ⟨lookup,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨exec,rest⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨supported,read⟩ := Bool.and_eq_true_iff.mp rest
    exact ⟨Strings.allowed_iff.mp valid,supported,checked.mp lookup,checked.mp exec,checked.mp read⟩
  intro ok
  rw [checked.mpr ok.method,Strings.allowed_iff.mpr ok.valid,checked.mpr ok.exec,
    ok.supported,checked.mpr ok.get]
  rfl

end JsProof.Test262.RegExpThrow.AbruptFlow
