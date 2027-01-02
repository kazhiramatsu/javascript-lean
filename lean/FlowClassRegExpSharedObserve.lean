import FlowClassRegExpSharedReceiver

/-! After a thrown exception, assert.throws reads the constructor of the thrown object. Retain its resulting heap. A successful invocation cannot discharge this assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpArray.ArrayFlow (create create_effect)
open StringCast (Registry Frame Fields)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open Values (Text)

open PrimitiveHome (key)

def checkError (i : ObjectId) : Code Unit :=
  (get i (key "constructor")).bind fun result =>
    expectTrue (decide (result = .normal (.object 5)))

theorem error_iff {i h t} : Runs machine (checkError i) h () t ↔
    Get getter h i (key "constructor") (.object i) 3 (.normal (.object 5),t) := by
  rw [checkError,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,read,ok⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp ok
    cases of_decide_eq_true eq
    exact Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff fires ..).mp read)
  exact fun seen => ⟨_,_,(Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp seen),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def observe : Expected → Objects.Completion V → Code Unit
  | .failure false,.typeError | .ignore,.normal _ => .done ()
  | .failure true,.throwValue (.object i) => checkError i
  | .same d,.normal (.primitive v) => expectTrue (Harness.same v d)
  | .nonNull,.normal v => expectTrue (decide (v ≠ .primitive .null))
  | _,_ => .blocked "unexpected protocol result"

theorem observe_iff {e h out t} : Runs machine (observe e out) h () t ↔ Observed e (out,h) t := by
  constructor
  · intro run
    cases e with
    | failure b =>
      rcases b with _|_ <;> rcases out with _|_|(_|i|_) <;> try solve | cases run
      · cases run; exact .typeError .typeError
      exact .raised (.raised (error_iff.mp run))
    | same d =>
      rcases out with (_|_|_)|_|_ <;> try solve | cases run
      obtain ⟨equal,rfl⟩ := (Confirms.test ..).run.mp run
      exact .same equal
    | ignore => cases out <;> cases run; exact .ignore
    | nonNull =>
      cases out with
      | normal v =>
        obtain ⟨ne,rfl⟩ := (Confirms.test ..).run.mp run
        exact .nonNull (of_decide_eq_true ne)
      | _ => cases run
  intro ok
  cases ok with
  | typeError accepted => cases accepted; exact .done
  | raised accepted =>
    cases accepted with
    | raised seen => exact error_iff.mpr seen
  | ignore => exact .done
  | same eq => exact (Confirms.test ..).run.mpr ⟨eq,rfl⟩
  | nonNull ne => exact (Confirms.test ..).run.mpr ⟨decide_eq_true ne,rfl⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
