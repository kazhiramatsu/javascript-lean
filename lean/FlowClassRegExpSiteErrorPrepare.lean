import FlowClassRegExpSiteErrorInput

/-! Input preparation cannot be caught by the assertion. Preserve the
    source order of receiver and subject construction and carry the
    updated getter registry into execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (sequence machine)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatch (Site Pattern regular literalId initial literal borrowedBase)
open RegExpMatch.SpeciesFlow (badGetter raised record record_result set_effect register register_effect
  flags define_flags reserve snapshot execute_iff fails)
open RegExpMatchReject (put)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open StringFlags.FlagFlow (definePlan define_effect)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V)

theorem customize_effect (p c) :
    Flow.Linear.effect (customize p c) (literal []).2 = (effect p c).map snapshot := by
  unfold effect
  cases c with
  | getConstructor | getFlags =>
    rw [customize,sequence,define_effect]
    dsimp only
    generalize StringFlags.define _ _ _ _ = result
    cases result <;> rfl
  | number =>
    rw [customize,sequence,record_result]
    dsimp only
    generalize RegExpMatch.fields _ _ = result
    rcases result with _ | ⟨i,h⟩
    · rfl
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,set_effect]
    generalize put _ _ _ _ = stored
    cases stored <;> rfl
  | getSpecies =>
    rw [customize,(RegExpMatch.SpeciesFlow.lookup ..).thenDo]
    dsimp only
    generalize RegExpMatch.resolve _ _ = yes
    cases yes with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,sequence,raised]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,set_effect]
      generalize put _ _ _ _ = stored
      cases stored <;> rfl
  | flags =>
    rw [customize,sequence,define_flags]
    dsimp only
    generalize RegExpMatch.defineFlags _ _ = result
    cases result <;> rfl
  | callSpecies => exact register_effect ..

def preparePlan : Input → Plan (Site Unit × V)
  | .borrowed yes s => (borrowed yes).bind fun site => .done (site,.primitive (.text s))
  | .direct p c s => (allocate []).bind fun _ =>
    (customize p c).bind fun site => .done (site,.primitive (.text s))
  | .subject p => (record throwing).bind fun i => (allocate []).bind fun j =>
    .read fun r => .done (⟨r,some p,j,false,none⟩,.object i)

theorem prepare_effect (input) :
    Flow.Linear.effect (preparePlan input) initial =
      (prepare input).map (fun v => (v,v.1.realm)) := by
  cases input with
  | borrowed yes s =>
    rw [preparePlan,sequence,borrowed_effect,prepare]
    cases plain yes <;> rfl
  | direct p c s =>
    rw [preparePlan,sequence,allocate_effect,Option.bind_eq_bind,Option.bind_some,sequence]
    have eq := customize_effect p c
    rw [literal] at eq
    rw [eq,prepare]
    cases effect p c <;> rfl
  | subject p =>
    rw [preparePlan,sequence,record_result,prepare]
    cases RegExpMatch.fields initial.heap throwing <;> rfl

end JsProof.Test262.RegExpMatchError.ErrorFlow
