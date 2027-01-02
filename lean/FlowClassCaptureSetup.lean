import FlowClassCaptureCells

/-! Compile the allocation, two initializers and both identifier reads.
    Flag slots belong to the literal, not to the comparison array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCaptureReset.ResetFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine Confirms expectTrue)
open Flow.Linear.Commands (receipt)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires allocate)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (path path_effect check_effect)
open RegExpUnit (indexKey inputKey)
open RegExpArray.ArrayFlow (sample sample_effect compareAt compare_effect loopAt loop_effect)

def attach (p : Program) (i : ObjectId) : Code ObjectId :=
  (place p.regexp (.object i)).bind fun _ =>
    (place p.input (.primitive (.text p.subject))).bind fun _ =>
      (path (operands p i)).bind fun _ => .done i

def prepare (p : Program) : Code ObjectId :=
  (cells p).bind fun _ => (allocate StringFlags.literal).bind (attach p)

theorem prepare_effect (p rx) :
    effect (prepare p) RegExpContext.initial = setup p rx := by
  rw [prepare,setup]
  apply Flow.Linear.Gate.changed (cells_effect p)
  intro s
  rw [sequence,allocate,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [attach]
  apply Flow.Linear.Gate.changed (place_effect ..)
  intro t
  apply Flow.Linear.Gate.changed (place_effect ..)
  intro u
  rw [(path_effect ..).thenDo,show (StringFlags.create ⟨s,{}⟩ rx.flags).1 =
    (s.allocate StringFlags.literal).1 by rfl]
  cases RegExpMatch.resolve u (operands p (s.allocate StringFlags.literal).1) <;> rfl

theorem view {p i h} (rx) (ran : Runs machine (prepare p) RegExpContext.initial i h) :
    Prepared p rx i h :=
  prepared ((prepare_effect p rx).symm.trans (Flow.Linear.runs_iff.mp ran))

end JsProof.Test262.RegExpCaptureReset.ResetFlow
