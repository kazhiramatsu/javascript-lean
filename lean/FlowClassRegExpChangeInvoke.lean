import FlowClassRegExpChangeInput

/-! Lookup precedes argument evaluation. Check the exit class or returned
    object identity against the actual post-call memory, including changes
    left behind on the TypeError route. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

def apply (i : ObjectId) (p f : V) (goal : Expect) : Plan Unit :=
  (Flow.Recompile.invoke port runtime (.object i) p f).bind fun answer =>
    expectTrue (decide (answer = goal.exit i))

theorem apply_iff {i p f goal} :
    Runs machine (apply i p f goal) m () t ↔
      Objects.RegExpRecompile.Compiled runtime m (.object i) p f (goal.exit i,t) := by
  rw [apply,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨correct,rfl⟩ := (Confirms.test ..).run.mp last
    rw [of_decide_eq_true correct] at ran
    exact (Flow.Recompile.invoke_iff models).mp ran
  intro done
  exact ⟨_,_,(Flow.Recompile.invoke_iff models).mpr done,(Confirms.test ..).run.mpr
    ⟨decide_eq_true rfl,rfl⟩⟩

theorem call_iff {i p f goal} :
    Runs machine (apply i p f goal) m () t ↔ call m i p f goal = some t := by
  rw [apply_iff]
  refine ⟨fun done => ?_,called⟩
  rw [call,Objects.RegExpRecompile.compiled_iff.mpr done]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  exact ite_eq_left rfl

def invokePlan (name : String) (i : ObjectId) (p : Pattern) (f : Option Text) (goal : Expect) :
    Plan Unit :=
  (before goal.path name i).bind fun _ =>
    (read (method i)).bind fun _ =>
      (argumentPlan name i p).bind fun v => apply i v (optional f) goal

theorem invoke_iff {name i p f g} :
    Runs machine (invokePlan name i p f g) m () t ↔ invoke m name i p f g = some t := by
  rw [invokePlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,entry,later⟩
    obtain ⟨⟨lookup,ref⟩,same⟩ := before_iff.mp entry
    subst u
    obtain ⟨_,w,method,more⟩ := Runs.bind_iff.mp later
    obtain ⟨found,again⟩ := read_iff.mp method
    subst w
    obtain ⟨_,_,arg,hit⟩ := Runs.bind_iff.mp more
    rw [invoke,resolves.mpr lookup,checked.mpr ref,checked.mpr found,
      ite_eq_left (by decide : (true && true && true) = true),argument_iff.mp arg]
    exact call_iff.mp hit
  intro result
  have seen := invoked result
  rw [invoke,resolves.mpr seen.error,checked.mpr seen.receiver,checked.mpr seen.lookup,
    ite_eq_left (by decide : (true && true && true) = true)] at result
  obtain ⟨⟨_,_⟩,arg,hit⟩ := Assign.bind_some_iff.mp result
  exact ⟨_,_,before_iff.mpr ⟨⟨seen.error,seen.receiver⟩,rfl⟩,
    .bind (read_iff.mpr ⟨seen.lookup,rfl⟩) (.bind (argument_iff.mpr arg) (call_iff.mpr hit))⟩

theorem invoke_again (eq : Same m n) {name i p f g} (hit : Invoked m name i p f g t) :
    ∃ u, Runs machine (invokePlan name i p f g) n () u ∧ Same t u := by
  obtain ⟨err,ref,member,v,x,arg,call⟩ := hit
  rw [eq.heap] at err ref member
  obtain ⟨_,value,kept⟩ := argument_again eq arg
  obtain ⟨_,ran,last⟩ := kept.compiled respects call
  exact ⟨_,.bind (before_iff.mpr ⟨⟨err,ref⟩,rfl⟩) (.bind
    (read_iff.mpr ⟨member,rfl⟩) (.bind value (apply_iff.mpr ran))),last⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
