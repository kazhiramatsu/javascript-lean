import FlowClassStringConvert
import FlowClassLinearFallback
import ObjectStringEntrance

/-! RequireObjectCoercible precedes conversion of the receiver,
    and only normalization requests a second conversion. Abrupt
    results retain the latest heap and bypass any normal continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.UnicodeSchedule
open Objects
open Values (Text)
open Linear (effect sequence machine Code)
open Objects.Strings
open Strings.Entrance (Form Failure)
open Linear (effect_of_implements)
variable {S A : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}
abbrev Script (S : Type) := Code (Heap S)

def secondary (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (s : Text) : Option Objects.Value → Script S Entrance.Result
  | none => .done (.ready s none)
  | some v =>
    if v = .undef then .done (.ready s (some .nfc))
    else (PatternActions.text m ops v).bind fun out => .done (Entrance.finish s out)

theorem secondary_effect (ok : Coercion.Models machine m ops.conversion) (s arg h) :
    effect (secondary m ops s arg) h = Entrance.second ops h s arg := by
  cases arg with
  | none => rfl
  | some v =>
    rw [secondary,Entrance.second]
    by_cases missing : v = .undef
    · rw [ite_eq_left missing,ite_eq_left missing];rfl
    rw [ite_eq_right missing,ite_eq_right missing,sequence,
      effect_of_implements (PatternActions.text_iff (ops := ops) ok v) h]
    cases Strings.toText ops h v with
    | none => rfl
    | some r => cases r;rfl

def start (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (v : Objects.Value) (arg : Option Objects.Value) : Script S Entrance.Result :=
  if Strings.nullish v then .done (.stop .typeError)
  else (PatternActions.text m ops v).bind fun
    | .typeError => .done (.stop .typeError)
    | .throwValue e => .done (.stop (.thrown e))
    | .normal s => secondary m ops s arg

theorem start_effect (ok : Coercion.Models machine m ops.conversion) (v arg h) :
    effect (start m ops v arg) h = Entrance.run ops h v arg := by
  rw [start,Entrance.run]
  cases Strings.nullish v
  · rw [ite_eq_right (by decide),sequence,
      effect_of_implements (PatternActions.text_iff (ops := ops) ok v) h]
    cases Strings.toText ops h v with
    | none => rfl
    | some r =>
      rcases r with ⟨(s|_|_),t⟩ <;> try rfl
      exact secondary_effect (ops := ops) ok s arg t
  rfl

theorem start_iff (ok : Coercion.Models machine m ops.conversion) {v arg h out t} :
    Runs machine (start m ops v arg) h out t ↔ Entrance.Ran ops h v arg out t := by
  rw [Linear.runs_iff,start_effect ok,Entrance.run_iff]

def resume (job : Script S Entrance.Result)
    (k : Text → Option Form → Script S (Except Failure A)) : Script S (Except Failure A) :=
  job.bind fun
    | .stop e => .done (.error e)
    | .ready s form => k s form

theorem resumed (ok : Coercion.Models machine m ops.conversion)
    {k : Text → Option Form → Script S (Except Failure A)} {f : Entrance.Continue S A}
    (exactK : ∀ s form h, effect (k s form) h = f s form h) (v arg h) :
    effect (resume (start m ops v arg) k) h = Entrance.execute ops h v arg f := by
  rw [resume,sequence,start_effect ok,Entrance.execute]
  cases Entrance.run ops h v arg with
  | none => rfl
  | some r =>
    rcases r with ⟨(s|_),t⟩
    · exact exactK _ _ _
    rfl

theorem interrupted (ok : Coercion.Models machine m ops.conversion)
    {v arg h e t} (stopped : Entrance.Stopped ops h v arg e t)
    (k : Text → Option Form → Script S (Except Failure A)) :
    Runs machine (resume (start m ops v arg) k) h (.error e) t :=
  .bind ((start_iff ok).mpr (Entrance.stopped_iff.mp stopped)) .done

end JsProof.Flow.UnicodeSchedule
