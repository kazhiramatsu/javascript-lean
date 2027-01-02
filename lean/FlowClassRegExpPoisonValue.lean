import FlowClassRegExpPoisonEntry

/-! Evaluate argument references without invoking conversion. Conversion is
    delayed until the RegExp operation inspects the selected value. -/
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

def input (s : Setup) (k : Sites) : Operand → Plan V
  | .poison =>
    (RegExpRecompile.ChangeFlow.read (RegExpBirth.lookup s.poison k.poison)).bind fun _ =>
      .done (.object k.poison)
  | .symbol =>
    (RegExpRecompile.ChangeFlow.read (RegExpCompileGuard.symbolRef s.symbol)).bind fun _ =>
      .done (.symbol RegExpCompileGuard.localId)
  | .absent => .done .undef
  | .text text => .done (.primitive (.text text))

theorem input_iff {s k x v} : Runs machine (input s k x) m v t ↔ Read s k m x v ∧ t = m := by
  constructor
  · intro hit
    cases x with
    | absent => cases hit; exact ⟨.absent,rfl⟩
    | text => cases hit; exact ⟨.text,rfl⟩
    | poison | symbol =>
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp hit
      cases last
      obtain ⟨seen,rfl⟩ := read_iff.mp first
      first | exact ⟨.poison seen,rfl⟩ | exact ⟨.symbol seen,rfl⟩
  rintro ⟨seen,eq⟩; subst t
  cases seen with
  | absent | text => exact .done
  | poison ref | symbol ref => exact .bind (read_iff.mpr ⟨ref,rfl⟩) .done

theorem get_iff {s k x v} : get s k m x = some v ↔ Read s k m x v := by
  refine ⟨read,?_⟩
  intro seen
  cases seen with
  | absent | text => rfl
  | poison hit | symbol hit => exact ite_eq_left (checked.mpr hit)

theorem transport (eq : Same m n) {s k x v} (seen : Read s k m x v) :
    Read s k n x v := by
  cases seen with
  | absent => exact .absent
  | text => exact .text
  | poison hit => rw [eq.heap] at hit;exact .poison hit
  | symbol hit => rw [eq.heap] at hit;exact .symbol hit

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
