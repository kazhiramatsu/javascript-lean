import FlowClassCollectorStore
import FlowClassMatchLogEntry
import FlowClassRegExpArrayFile
import Test262RegExpCollect
import ObjectPostTestBounded

/-! Relational logging resolves the current push method and increments the observer only after the array write succeeds. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def logResult (l : Log) (s : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.check l.lookup).bind fun _ => .read fun h =>
    (Flow.CallbackPush.writeDecoded l.id (cursor h) (.primitive (.text s))).bind fun _ =>
      .read fun t => .write (advance t) (.done ())

theorem log_result_iff : Runs machine (logResult l s) h () t ↔ Recorded l h s t := by
  rw [logResult,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,look,rest⟩
    obtain ⟨found,rfl⟩ := (check_effect ..).run.mp look
    obtain ⟨_,_,shifted,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp rest)
    obtain ⟨o,p,old,stored,rfl⟩ := Flow.CallbackPush.decoded_run.mp shifted
    cases Flow.Linear.runs_iff.mp last
    exact ⟨checked.mp found,⟨o,p,old,stored,rfl⟩,rfl,rfl⟩
  intro ok
  obtain ⟨o,p,old,stored,rfl⟩ := ok.write
  exact ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr ok.method,rfl⟩,
    Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨(),h.setNode l.id p,
      Flow.CallbackPush.decoded_run.mpr ⟨o,p,old,stored,rfl⟩,Flow.Linear.runs_iff.mpr rfl⟩)⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
