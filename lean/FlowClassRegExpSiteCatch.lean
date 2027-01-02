import FlowClassRegExpSiteErrorPrepare
import FlowClassRegExpSharedObserve

/-! The constructor assertion is a heap read after an actual throw.
    Both a blocked operation and an unexpected normal return fail it. -/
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

def expect : Bool → Objects.Completion Strings.Iteration.Cursor → Code Unit
  | false,.typeError => .done ()
  | true,.throwValue (.object i) => RegExpProtocol.ProtocolFlow.checkError i
  | _,_ => .blocked "unexpected completion or constructor"

theorem expect_iff {b c h t} :
    Runs machine (expect b c) h () t ↔ StringIterationError.Observed b h c t := by
  constructor
  · intro ran
    rcases b with _|_ <;> rcases c with _|_|(_|i|_) <;> try solve | cases ran
    · cases ran; exact .typeError
    exact .raised (RegExpProtocol.ProtocolFlow.error_iff.mp ran)
  intro v
  cases v with
  | typeError => exact .done
  | raised seen => exact RegExpProtocol.ProtocolFlow.error_iff.mpr seen

def code (p : Program) : Plan Unit :=
  (preparePlan p.input).bind fun (s,arg) =>
    heapCell.embed ((RegExpMatch.SpeciesFlow.execute s RegExpMatch.SpeciesFlow.fail build arg).bind
      fun c => expect p.harness (erase c))

theorem prepare_iff {input s arg r} :
    Runs machine (preparePlan input) initial (s,arg) r ↔
    prepare input = some (s,arg) ∧ r = s.realm := by
  rw [Flow.Linear.runs_iff,prepare_effect]
  constructor
  · intro yes
    obtain ⟨_,made,last⟩ := Assign.map_some yes
    cases last
    exact ⟨made,rfl⟩
  rintro ⟨made,rfl⟩
  rw [made]
  rfl

end JsProof.Test262.RegExpMatchError.ErrorFlow
