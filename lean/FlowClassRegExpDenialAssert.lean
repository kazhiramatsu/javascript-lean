import FlowClassRegExpDenialCall

/-! Assertion evaluation resolves the expected error first, looks up the
    receiver path, evaluates the operand, and checks the exact exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileGuard.GuardFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpRecompile (Machine methodId initial runtime Expect)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session
  read_iff beginScript begin_iff start_again models port respects)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
variable {m n t : Machine}

def assertion (site : Site) (i : ObjectId) (goal : Expect) (x : Input) : Plan Unit :=
  (route goal.path).bind fun _ => (route (access i site)).bind fun _ =>
    (value x).bind fun v => (call i v site).bind fun out =>
      expectTrue (decide (out = goal.exit i))

theorem asserted_iff {site i goal x} :
    Runs machine (assertion site i goal x) m () t ↔ Asserted site i m goal x t := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,first,more⟩
    obtain ⟨error,eq⟩ := route_iff.mp first
    subst a
    obtain ⟨_,b,second,body⟩ := Runs.bind_iff.mp more
    obtain ⟨lookup,eq⟩ := route_iff.mp second
    subst b
    obtain ⟨v,u,arg,rest⟩ := Runs.bind_iff.mp body
    obtain ⟨_,_,ran,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp last
    rw [of_decide_eq_true same] at ran
    exact ⟨error,lookup,v,u,operand_iff.mp arg,attempt_iff.mp ran⟩
  rintro ⟨error,lookup,v,u,arg,run⟩
  exact ⟨_,_,route_iff.mpr ⟨error,rfl⟩,.bind (route_iff.mpr ⟨lookup,rfl⟩)
    (.bind (operand_iff.mpr arg) (.bind (attempt_iff.mpr run)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)))⟩

theorem assertion_iff {site i goal x} :
    Runs machine (assertion site i goal x) m () t ↔ assertThrows site i m goal x = some t := by
  rw [asserted_iff]
  refine ⟨?_,asserted⟩
  rintro ⟨error,lookup,v,u,arg,run⟩
  rw [assertThrows,ite_eq_left (Bool.and_eq_true_iff.mpr
    ⟨resolves.mpr error,resolves.mpr lookup⟩),value_iff.mp (operand_iff.mpr arg)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [call_iff.mp (attempt_iff.mpr run)]
  dsimp only [Option.bind_some]
  exact ite_eq_left rfl

theorem assert_again (eq : Same m n) {site i goal x} (hit : Asserted site i m goal x t) :
    ∃ u, Runs machine (assertion site i goal x) n () u ∧ Same t u := by
  obtain ⟨error,lookup,v,u,arg,run⟩ := hit
  rw [eq.heap] at error lookup
  obtain ⟨_,got,kept⟩ := value_again eq arg
  obtain ⟨_,ran,last⟩ := call_again kept run
  exact ⟨_,asserted_iff.mpr ⟨error,lookup,_,_,operand_iff.mp got,attempt_iff.mp ran⟩,last⟩

end JsProof.Test262.RegExpCompileGuard.GuardFlow
