import FlowClassRegExpStepFlexible
import FlowClassRegExpSiteFlagValue
import FlowLinearIsolate

/-! Materialize the optional species holder before assigning it to the
    constructor. Definition of a shadowing flags descriptor is distinct from assignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate isolate_eq)
open Flow.Linear.Commands (receipt)
open RegExpMatch (Literal Site)
open RegExpMatch.SpeciesFlow (set set_effect lookup reserve flags define_flags)
open RegExpMatchInput (Change resultText nullish change argument setup Prepared)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpSteps.StepFlow (Schedule comparePlan Sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (Code V allocate)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open Values (Text)
variable {h t : World} {x : Row} {s : Site Unit} {a : V} {l : Literal} {op : Change}

def alter (i : ObjectId) : Change → Plan Unit
  | .constructor => set i ctorKey .undef
  | .species b =>
    (heapCell.embed (RegExpMatch.AccessFlow.path RegExpMatchReject.speciesKey)).bind fun _ =>
    (heapCell.embed (allocate (proto 0 [(StringMatchIterator.species,.fresh (nullish b))]))).bind
      fun j => set i ctorKey (.object j)
  | .flags s false => StringFlags.FlagFlow.definePlan i Strings.Protocol.flags (.data (.text s) false)
  | .flags s true =>
    if i = RegExpMatch.literalId then flags (resultText s)
    else .blocked "unexpected literal location"
  | .argument => .done ()

theorem alter_effect (i op r) : effect (alter i op) r = (change r i op).map receipt := by
  cases op with
  | constructor =>
    rw [alter,set_effect,change]
    cases RegExpMatchReject.put .. <;> rfl
  | species b =>
    rw [alter,(RegExpMatch.SpeciesFlow.lookup ..).thenDo,change]
    cases RegExpMatch.resolve r.heap RegExpMatchReject.speciesKey with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,sequence,reserve]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [set_effect]
      cases r.heap.allocate _ with
      | mk j w =>
        dsimp only
        cases RegExpMatchReject.put .. <;> rfl
  | flags s b =>
    cases b with
    | false => exact StringFlags.FlagFlow.define_effect ..
    | true =>
      rw [alter,change,RegExpMatchInput.fromObject]
      by_cases id : i = RegExpMatch.literalId
      · rw [ite_eq_left id,ite_eq_left id,define_flags]
      rw [ite_eq_right id,ite_eq_right id]
      rfl
  | argument => rfl

def subject (txt : Text) : Change → Code V
  | .argument => (literalFields (resultText txt)).bind fun i => .done (.object i)
  | _ => .done (.primitive (.text txt))

theorem subject_effect (txt op h) : effect (subject txt op) h = argument h txt op := by
  cases op with
  | argument =>
    rw [subject,sequence,record_effect,argument]
    cases RegExpMatch.fields .. <;> rfl
  | _ => rfl

end JsProof.Test262.RegExpMatchIterator.MatchFlow
