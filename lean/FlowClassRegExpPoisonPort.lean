import FlowClassRegExpPoisonReceiver

/-! Use ordinary conversion plans for @@toPrimitive, toString and valueOf.
    Conversion can change the heap and throw. It does not change matcher slots. -/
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

def port : Flow.Recompile.Port RegExpCell.Rule State :=
  ⟨fire,fun v => storage.embed
    (Flow.PatternActions.text StringScripts.StringFlow.methods operations v)⟩

theorem models : Flow.Recompile.Models port runtime := by
  refine ⟨fires,?_⟩
  intro v m a t
  change Runs machine (storage.embed
    (Flow.PatternActions.text StringScripts.StringFlow.methods operations v)) m a t ↔
      convert m v = some (a,t)
  rw [storage.frame,convert,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨h,ran,rfl⟩
    exact ⟨(a,h),(Flow.PatternActions.text_iff (ops := operations)
      StringScripts.StringFlow.models v).mp ran,rfl⟩
  rintro ⟨⟨v,h⟩,hit,last⟩
  cases last
  exact ⟨h,(Flow.PatternActions.text_iff (ops := operations)
    StringScripts.StringFlow.models _).mpr hit,rfl⟩

theorem respects : Flow.Recompile.Respects runtime := by
  intro m n x a t eq hit
  obtain ⟨⟨v,h⟩,converted,last⟩ := Assign.bind_some_iff.mp hit
  cases last
  rw [eq.heap] at converted
  exact ⟨_,Assign.bind_some_iff.mpr ⟨_,converted,rfl⟩,eq.edit h⟩

theorem pattern_short_circuit {i p j v} (branded : m.slots i = some p)
    (ordinary : m.slots j = none)
    (abrupt : Runs machine (port.convert (.object j)) m (.throwValue v) t) (f : V) :
    Runs machine (Flow.Recompile.invoke port runtime (.object i) (.object j) f)
      m (.raised v) t := by
  obtain ⟨hit,unchanged⟩ := converted ((models.convert _).mp abrupt)
  exact (Flow.Recompile.invoke_iff models).mpr (Objects.RegExpRecompile.compiled_iff.mp
    (pattern_first branded ordinary hit unchanged f))

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
