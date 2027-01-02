import FlowClassRegExpAliasStatement

/-! Compose arbitrary statement prefixes through the same matcher table
    and preserve the selected receiver when cloning from an alias. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

def schedule : Schedule Statement where
  command := statement
  step := step
  Step := Step
  execute := execute
  Ran := Ran
  empty _ := rfl
  cons _ _ _ := rfl
  nil := ⟨fun r => by cases r;rfl,fun e => by cases e;exact .done⟩
  next := ⟨fun r => by cases r; exact ⟨_,by assumption,by assumption⟩,
    fun ⟨_,first,last⟩ => .more first last⟩
  exactStep := statement_iff
  sound := observed
  again := fun eq hit => again eq hit

theorem cloned {i j k name p f} (old : m.slots j = some p)
    (ref : Read m k j)
    (run : Runs machine (invokePlan name (.variableRef k) f) m i t) :
    RegExpRecompile.optional f = .undef ∧
    (∃ q, t.slots i = some q ∧ q.source = p.source ∧ q.flags = p.flags) ∧
    ∀ l, l ≠ i → t.slots l = m.slots l := by
  obtain ⟨_,_,v,u,arg,call⟩ := invoked (invoke_iff.mp run)
  cases arg with
  | variableRef seen =>
    cases Option.some.inj ((reference_iff.mpr ref).symm.trans (reference_iff.mpr seen))
    exact copy_slots old call

def session (p : Program) : Session Unit Statement where
  init := RegExpRecompile.initial
  entry := reserves p.names
  entered _ := Declared RegExpRecompile.initial p.names
  steps _ := schedule
  script := p.body
  valid := declared_iff.mp
  make := fun ready => ⟨_,declared_iff.mpr ready,Same.refl _⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
