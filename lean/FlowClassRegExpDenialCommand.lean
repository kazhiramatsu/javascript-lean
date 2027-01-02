import FlowClassRegExpDenialAssert

/-! These commands do not compare rendered strings. Both policies execute
    identical paths, including the lastIndex observations after an exception. -/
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

def command (site : Site) (i : ObjectId) : Command → Plan Unit
  | .typeof text => (route (typePath site)).bind fun _ => expectTrue (decide (text = functionName))
  | .throws goal x => assertion site i goal x
  | .given n => RegExpRecompile.ChangeFlow.command .checked site.name i (.action (.position n))
  | .index n => RegExpRecompile.ChangeFlow.command .checked site.name i (.action (.inspect (.index n)))

theorem command_iff {site i c} :
    Runs machine (command site i c) m () t ↔ step site i m c = some t := by
  cases c with
  | given | index => rw [command,step,RegExpRecompile.ChangeFlow.command_iff]
  | throws => exact assertion_iff
  | typeof text =>
    rw [command,Runs.bind_iff,step]
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨seen,rfl⟩ := route_iff.mp first
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp last
      exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨resolves.mpr seen,eq⟩)
    intro hit
    split at hit
    next ok =>
      cases hit
      obtain ⟨seen,eq⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨_,_,route_iff.mpr ⟨resolves.mp seen,rfl⟩,(Confirms.test ..).run.mpr ⟨eq,rfl⟩⟩
    next => cases hit

theorem again (eq : Same m n) {site i c} (hit : Step site i m c t) :
    ∃ u, Runs machine (command site i c) n () u ∧ Same t u := by
  cases hit with
  | typeof seen =>
    rw [eq.heap] at seen
    exact ⟨n,.bind (route_iff.mpr ⟨seen,rfl⟩) ((Confirms.test ..).run.mpr
      ⟨decide_eq_true rfl,rfl⟩),eq⟩
  | throws seen => exact assert_again eq seen
  | given seen | index seen => exact RegExpRecompile.ChangeFlow.command_again eq seen

end JsProof.Test262.RegExpCompileGuard.GuardFlow
