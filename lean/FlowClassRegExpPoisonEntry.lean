import FlowClassRegExpPoisonHolder

/-! Prepare both object identities in declaration order and keep their aliasing
    behavior through compilation and the error constructor lookup. -/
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

def setup (s : Setup) : Plan Sites :=
  (reserves s.names).bind fun _ => (symbolPlan (some s.symbol)).bind fun _ =>
    (build false s.source).bind fun i => (place s.subject .undef i).bind fun _ =>
      (holderPlan s.poison).bind fun j => .done ⟨i,j⟩

theorem setup_iff {s k} :
    Runs machine (setup s) initial k t ↔ prepare s = some (k,t) := by
  rw [setup,Runs.bind_iff,prepare]
  constructor
  · rintro ⟨_,_,decl,more⟩
    obtain ⟨_,_,sym,next⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,make,put⟩ := Runs.bind_iff.mp next
    obtain ⟨_,_,changed,create⟩ := Runs.bind_iff.mp put
    obtain ⟨_,_,holder,last⟩ := Runs.bind_iff.mp create
    cases last
    rw [reserves_iff.mp decl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [symbol_checked.mp sym]
    dsimp only [Option.bind_some]
    rw [build_iff.mp make]
    dsimp only [Option.bind_some]
    rw [place_iff.mp changed]
    dsimp only [Option.bind_some]
    rw [holder_iff.mp holder]
    rfl
  intro ok
  obtain ⟨_,decl,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sym,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨_,_⟩,make,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,put,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨_,_⟩,holder,done⟩ := Assign.bind_some_iff.mp r
  cases done
  exact ⟨_,_,reserves_iff.mpr decl,.bind (symbol_checked.mpr sym)
    (.bind (build_iff.mpr make) (.bind (place_iff.mpr put) (.bind (holder_iff.mpr holder) .done)))⟩

theorem setup_again {s k} (ready : Prepared s k m) :
    ∃ u, Runs machine (setup s) initial k u ∧ Same m u := by
  obtain ⟨_,_,_,_,decl,sym,rx,put,held⟩ := ready
  obtain ⟨_,make,a⟩ := build_again (Same.refl _) rx
  obtain ⟨_,write,b⟩ := heap_again a (placed_iff.mpr put)
  obtain ⟨_,holder,last⟩ := holder_again b held
  exact ⟨_,.bind (declared_iff.mpr decl) (.bind (symbol_iff.mpr sym)
    (.bind make (.bind write (.bind holder .done)))),last⟩

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
