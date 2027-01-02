import FlowClassStringStart
import FlowClassStringCasing
import ObjectStringLocaleASCII

/-! A shared body handles locale-independent calls and the admitted
    locale domain. The host conclusion requires explicit row agreement
    on that domain and does not replace it with an arbitrary locale. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.UnicodeSchedule
open Objects
open Values (Text)
open Linear (effect sequence machine Code)
open Objects.Strings
open Strings.Casing (Direction)
open Strings.Entrance (Form Failure)
open Linear (effect_of_implements)
variable {S A : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}
open Strings.LocaleCase (Domain)

def finish (domain : Domain) (d : Direction) (s : Text) (_ : Option Form) :
    Script S (Except Failure Text) :=
  if domain d s then
    (casing d s).bind fun out =>
      if out.length ≤ 9007199254740991 then .done (.ok out)
      else .blocked "casing result too long"
  else .blocked "outside observed locale domain"

theorem finish_effect (domain d s f) (h : Heap S) :
    effect (finish domain d s f) h = LocaleCase.finish domain d s f h := by
  rw [finish,LocaleCase.finish]
  cases domain d s
  · rfl
  rw [ite_eq_left rfl,ite_eq_left rfl,sequence,casing_effect,Casing.finish]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  by_cases ok : (Casing.transform d s).length ≤ 9007199254740991
  · rw [ite_eq_left ok,ite_eq_left ok];rfl
  rw [ite_eq_right ok,ite_eq_right ok];rfl

def applyCase (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S) (domain : Domain)
    (d : Direction) (v : Objects.Value) :=
  resume (start m ops v none) (finish domain d)

theorem case_effect (ok : Coercion.Models machine m ops.conversion) (domain d v h) :
    effect (applyCase m ops domain d v) h = LocaleCase.run domain d ops h v :=
  resumed ok (finish_effect domain d) _ _ _

theorem locale_iff (ok : Coercion.Models machine m ops.conversion) {d v h s t} :
    Runs machine (applyCase m ops LocaleCase.admitted d v) h (.ok s) t ↔
      LocaleCase.Normal LocaleCase.admitted d ops h v s t ∧
        ∀ engine, LocaleCase.Observed engine →
          LocaleCase.execute engine d ops h v = some (.ok s,t) := by
  rw [Linear.runs_iff,case_effect ok,LocaleCase.normal_iff]
  exact ⟨fun normal => ⟨normal,fun _ host => normal.runs host.agrees⟩,And.left⟩

def allPoints : Domain := fun _ _ => true

theorem case_iff (ok : Coercion.Models machine m ops.conversion) {d v h s t} :
    Runs machine (applyCase m ops allPoints d v) h (.ok s) t ↔ Casing.Normal d ops h v s t := by
  rw [Linear.runs_iff,case_effect ok]
  exact Casing.normal_iff

theorem failed_iff (ok : Coercion.Models machine m ops.conversion) {domain d v h e t} :
    Runs machine (applyCase m ops domain d v) h (.error e) t ↔ Entrance.Stopped ops h v none e t := by
  rw [Linear.runs_iff,case_effect ok,LocaleCase.failure_iff]

end JsProof.Flow.UnicodeSchedule
