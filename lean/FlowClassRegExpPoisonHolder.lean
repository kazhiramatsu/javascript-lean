import FlowClassRegExpDenialFile
import Test262RegExpCompileCoercion

/-! Allocate the object and the throwing method before publishing its binding.
    The new holder does not replace the current compiled matcher. -/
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

def publish (name : String) : Code ObjectId :=
  (literalFields poison).bind fun i =>
    (Flow.ScriptCell.install fire globalId (key name) (.object i)).bind fun _ => .done i

def holderPlan (name : String) : Plan ObjectId := storage.embed (publish name)

theorem holder_iff {name i} :
    Runs machine (holderPlan name) m i t ↔ holder m name = some (i,t) := by
  rw [holderPlan,storage.frame,holder]
  constructor
  · rintro ⟨_,code,rfl⟩
    obtain ⟨_,_,make,rest⟩ := Runs.bind_iff.mp code
    obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp rest
    cases done
    rw [Flow.Linear.runs_iff,record_effect] at make
    erw [make]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [(Flow.ScriptCell.installed fires).mp set]
    rfl
  intro ok
  obtain ⟨⟨_,_⟩,make,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,set,last⟩ := Assign.bind_some_iff.mp more
  cases last
  exact ⟨_,.bind (Flow.Linear.runs_iff.mpr ((record_effect ..).trans make))
    (.bind ((Flow.ScriptCell.installed fires).mpr set) .done),rfl⟩

theorem held_iff {name i} :
    Runs machine (holderPlan name) m i t ↔ Held m name i t := by
  rw [holder_iff]
  refine ⟨held,?_⟩
  rintro ⟨h,make,_,set,slots⟩
  rw [holder,make]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [(Flow.ScriptCell.installed fires).mp ((Flow.ScriptCell.placed fires true).mpr (set true))]
  dsimp only [Option.bind_some]
  rw [← slots]
  rfl

theorem holder_again (eq : Same m n) {name i} (hit : Held m name i t) :
    ∃ u, Runs machine (holderPlan name) n i u ∧ Same t u := by
  obtain ⟨h,make,empty,set,slots⟩ := hit
  rw [eq.heap] at make empty
  refine ⟨{n with heap := t.heap},held_iff.mpr ⟨h,make,empty,set,rfl⟩,rfl,?_⟩
  rw [slots]
  exact eq.slot

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
