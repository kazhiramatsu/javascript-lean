import FlowClassRegExpPoisonInvoke

/-! Resume with the actual state of the failing conversion and recheck any
    subsequent property or matcher access with the selected policy. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileCoercion.PoisonFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires Code)
open StringScripts (operations State)
open RegExpIterator (globalId)
open RegExpSetSite (Literal)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session read_iff
  build build_iff build_again heap_again)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
open RegExpCompileGuard.GuardFlow (symbolPlan symbol_iff symbol_checked)
open RegExpCursor.CursorFlow (literalFields record_effect)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

def command (s : Setup) (k : Sites) (policy : Policy) : Command → Plan Unit
  | .fail probe => invokePlan s k probe
  | .run a => RegExpRecompile.ChangeFlow.command policy s.subject k.subject (.action a)

theorem command_iff {s k c} :
    Runs machine (command s k .checked c) m () t ↔ step s k m c = some t := by
  cases c with
  | fail => exact invoke_iff
  | run => rw [command,step,RegExpRecompile.ChangeFlow.command_iff]

theorem follows {s k c} (ran : Runs machine (command s k .observed c) m () t) :
    Step s k m c t := by
  cases c with
  | fail => exact .fail (invoked (invoke_iff.mp ran))
  | run => exact .run (RegExpRecompile.ChangeFlow.follows ran)

theorem again (eq : Same m n) {s k c} (seen : Step s k m c t) :
    ∃ u, Runs machine (command s k .observed c) n () u ∧ Same t u := by
  cases seen with
  | fail hit => exact invoke_again eq hit
  | run hit => exact RegExpRecompile.ChangeFlow.command_again eq hit

def schedule (s : Setup) (k : Sites) : Schedule Command where
  command := command s k
  step := step s k
  Step := Step s k
  execute := execute s k
  Ran := Ran s k
  empty _ := rfl
  cons _ _ _ := rfl
  nil := ⟨fun r => by cases r;rfl,fun e => by cases e;exact .done⟩
  next := ⟨fun r => by cases r with | more first rest => exact ⟨_,first,rest⟩,
    fun ⟨_,first,last⟩ => .more first last⟩
  exactStep := command_iff
  sound := follows
  again := fun eq hit => again eq hit

def session (p : Program) : Session Sites Command where
  init := initial
  entry := setup p.setup
  entered := Prepared p.setup
  steps := schedule p.setup
  script := p.body
  valid := fun hit => prepared (setup_iff.mp hit)
  make := setup_again

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
