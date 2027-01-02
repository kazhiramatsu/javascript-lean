import FlowClassRegExpDenialCommand

/-! Combine setup and all subsequent probes, with one fixed call site. -/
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

def schedule (site : Site) (i : ObjectId) : Schedule Command where
  command := fun _ => command site i
  step := step site i
  Step := Step site i
  execute := execute site i
  Ran := Ran site i
  empty _ := rfl
  cons _ _ _ := rfl
  nil := ⟨fun r => by cases r;rfl,fun e => by cases e;exact .done⟩
  next := ⟨fun r => by cases r with | more first rest => exact ⟨_,first,rest⟩,
    fun ⟨_,first,last⟩ => .more first last⟩
  exactStep := command_iff
  sound := fun hit => stepped (command_iff.mp hit)
  again := fun eq hit => again eq hit

def session (p : Program) : Session ObjectId Command where
  init := initial
  entry := setup p.site
  entered := Prepared p.site
  steps := schedule p.site
  script := p.body
  valid := fun hit => prepared (setup_iff.mp hit)
  make := setup_again

end JsProof.Test262.RegExpCompileGuard.GuardFlow
