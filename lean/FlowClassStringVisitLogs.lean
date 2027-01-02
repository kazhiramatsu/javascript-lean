import FlowClassStringVisitCalls

/-! Read each flag against both worlds. The ordinary argument binding is inspected in the setup frame and the actual value in the completed heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

open StringScripts.StringFlow (assertResult assert_effect observed_iff)

def flag (h : World) (o : Observation) : Code Unit :=
  (expectTrue (initialized h o.name)).bind fun _ =>
    .read fun t => expectTrue (decide (t.extra.read o.name = some (.primitive (.flag o.value))))

theorem flag_effect (h t o) : Confirms t (flag h o) (agrees h t o) :=
  (Confirms.test ..).conj (show Confirms _ (.read _) _ from Confirms.test ..)

theorem flags_effect (h t xs) :
    Confirms t (Flow.Series.compile (flag h) xs) (xs.all (agrees h t)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Flow.Series.compile]
    exact (flag_effect h t x).conj ih

theorem agreed_iff {h t updates xs} (written : Written h t updates) :
    xs.all (agrees h t) = true ↔ Agreed h t updates xs := by
  refine ⟨agreed written,?_⟩
  intro all
  induction all with
  | done => rfl
  | step prior final _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true,agrees,Bool.and_eq_true]
    refine ⟨⟨?_,decide_eq_true final⟩,ih⟩
    rw [initialized,prior]
    exact decide_eq_true rfl

def validate (p : Program) (h : World) (out : Strings.Trace State) : Code Unit :=
  (assertResult out.result p.expected).bind fun _ => Flow.Series.compile (flag h) p.observations

theorem validate_effect (p h out) :
    Confirms out.heap (validate p h out)
      (p.expected.test out && p.observations.all (agrees h out.heap)) :=
  (assert_effect out p.expected).conj (flags_effect ..)

end JsProof.Test262.StringVisit.VisitFlow
