import FlowClassExecHeldResult

/-! The exec callback always returns the same result identity while
    reads of its zero accessor allocate new conversion objects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecReuse.ReuseFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase lastKey)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open RegExpContext.ContextFlow (heapCell)
open RegExpWord (matcherId)
open RegExpIterator (initial)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code allocate operand operand_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {b : Plan} {stream : Stream}
  {p : Program} {phase : Phase} {pad : Padding}

def save : RegExpActions.ActionFlow.Port Capture := fun c i _ => .read fun h =>
  .write {h with extra.locals := ⟨c.saved,.object i,false⟩ :: h.extra.locals}
    (.done (.normal (.object c.result)))

theorem implements : RegExpActions.ActionFlow.Implements save callback := by
  intro c i s h
  rfl

theorem saved {c i out} (ran : Runs machine (save c i s) h out t) :
    out = .normal (.object c.result) ∧ captured c t = some (.object i) ∧ t.nodes = h.nodes := by
  have eq := Flow.Linear.runs_iff.mp ran
  rw [implements c i s h] at eq
  cases eq
  exact ⟨rfl,(captures c h i 0 s).2⟩

def getter (b : Plan) (s : Text) (scope : StringFlags.Scope) :
    Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun fn self args =>
  if fn = b.id then
    (operand (.object [(Conversion.toStringKey,.method (body s))])).bind fun v =>
      .done (.normal v)
  else StringFlags.FlagFlow.handler scope fn self args

theorem dispatch (b s scope) :
    Flow.OrdinaryAccess.Dispatches machine (getter b s scope) (read b s scope) := by
  intro fn self args h out t
  dsimp only [getter,read]
  by_cases same : fn = b.id
  · rw [ite_eq_left same,ite_eq_left same,Flow.Linear.runs_iff,sequence,
      operand_effect,converted_object]
    rfl
  rw [ite_eq_right same,ite_eq_right same]
  exact StringFlags.FlagFlow.handles scope fn self args

theorem fresh_read {scope out}
    (ok : Runs machine (getter b s scope b.id (.object b.capture.result) []) h out t) :
    ∃ i, out = .normal (.object i) ∧ h.node i = none ∧
      t.node i = some (proto 0 [(Conversion.toStringKey,.fresh (.object h.nodes.length))]) := by
  have eq := (dispatch b s scope _ _ _).mp ok
  dsimp only at eq
  rw [returned_fresh] at eq
  cases eq
  have absent := (h.allocate {}).2.allocate_fresh
    (proto 0 [(Conversion.toStringKey,.fresh (.object h.nodes.length))])
  refine ⟨_,rfl,?_,Heap.node_allocate (h.allocate {}).2 _⟩
  cases was : h.node (h.allocate {}).2.nodes.length with
  | none => exact was
  | some o =>
    have bad := absent.symm.trans (Heap.allocate_preserves was {})
    cases bad

end JsProof.Test262.RegExpExecReuse.ReuseFlow
