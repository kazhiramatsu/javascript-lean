import JModelArraySetterLoop
import JModelArraySetterPrefix

/-! Split the exact traversal at a selected event. Resolve the getter on
the live heap there. An inherited getter sees the traversal receiver;
the following invocation starts on the heap returned by that getter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open Objects.ArrayCallback (Event Trail)
open CallbackSegment (Site)
variable {r : ArrayCallback.Request} {tr : Trail SetterScripts.State}
  {xs ys : List Event} {ev : Event}

theorem location (done : Monitored entries fs r h tr) (selected : tr.events = xs ++ ev :: ys) :
    Nonempty (Site (SetterScripts.ops entries fs) h r tr xs ev ys) :=
  done.1.whole.at_event selected

theorem probed (atPos : Site (SetterScripts.ops entries fs) h r tr xs ev ys) :
    ∃ after, ArraySearch.probe (SetterScripts.ops entries fs).base atPos.loop.method.probe
        atPos.live atPos.loop.receiver ev.index = some (ev.slot,after) ∧
      atPos.loop.applySlot atPos.state ev.index (ev.slot,after) =
        some (atPos.turn.result,atPos.turn.heap) := by
  have ran := atPos.ran
  rw [ArrayCallback.Loop.tick] at ran
  obtain ⟨⟨v,after⟩,read,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨out,post⟩,finished,eq⟩ := Assign.map_some rest
  rw [ArrayCallback.Loop.probe,Flow.Callback.prepared_ops atPos.prepared] at read
  have event := atPos.observed
  rw [← eq] at event
  rw [← congrArg Event.index event,← congrArg Event.slot event]
  rw [← eq]
  exact ⟨after,read,finished⟩

theorem present {n hit m}
    (found : search h i (Assign.indexKey n) h.nodes.length = some (some hit)) :
    ArraySearch.probe (SetterScripts.ops entries fs).base m h i n =
      (SetterScripts.get entries h i (Assign.indexKey n)).map (Outcome.map some) := by
  cases m with
  | includes => rfl
  | indexOf | lastIndexOf =>
    rw [ArraySearch.probe]
    · dsimp only [SetterScripts.ops,CallbackScripts.ops,SearchEffects.ops]
      rw [found]
      rfl
    · intro eq; cases eq

theorem actual_getter (atPos : Site (SetterScripts.ops entries fs) h r tr xs ev ys)
    {owner id setter en conf}
    (found : search atPos.live atPos.loop.receiver (Assign.indexKey ev.index)
      atPos.live.nodes.length = some (some ⟨owner,.accessor (some id) setter en conf⟩)) :
    ∃ cb out after, SearchEffects.findBody atPos.live id = some cb ∧
      Runs machine (body entries (.object atPos.loop.receiver) cb)
        (SearchEffects.note atPos.live id (.object atPos.loop.receiver)) out after ∧
      Get (SetterScripts.total entries) atPos.live atPos.loop.receiver (Assign.indexKey ev.index)
        (.object atPos.loop.receiver) atPos.live.nodes.length (out,after) ∧
      Outcome.map some (out,after) = (ev.slot,after) ∧
      atPos.loop.applySlot atPos.state ev.index (ev.slot,after) =
        some (atPos.turn.result,atPos.turn.heap) := by
  obtain ⟨after,hit,finish⟩ := probed atPos
  rw [present found] at hit
  obtain ⟨⟨out,post⟩,read,eq⟩ := Assign.map_some hit
  have postEq : post = after := congrArg Prod.snd eq
  subst post
  have ran : Runs machine (load entries atPos.loop.receiver (Assign.indexKey ev.index))
      atPos.live out after := by rw [runs_iff,load_effect]; exact read
  obtain ⟨cb,foundBody,ranBody⟩ := (getter found).mp ran
  exact ⟨_,_,_,foundBody,ranBody,load_get ran,eq,finish⟩

theorem actual_callback (atPos : Site (SetterScripts.ops entries fs) h r tr xs ev ys)
    {fn : ArrayCallback.Invocation} (sends : ev.call = some fn) :
    ∃ x start out post, atPos.loop.probe atPos.live ev.index = some (.normal (some x),start) ∧
      atPos.loop.callFor atPos.state ev.index x = some fn ∧
      Runs machine (invoke fs fn) start out post ∧
      Outcome.bind (out,post) (fun answer t => atPos.loop.result t atPos.state ev.index x answer) =
        some (atPos.turn.result,atPos.turn.heap) := by
  obtain ⟨x,start,out,post,read,call,ran,_,answer⟩ := atPos.invoked sends
  refine ⟨_,_,_,_,read,call,?_,answer⟩
  rw [runs_iff,invoke_effect]
  exact ran

end JsProof.JSCert.Registered.ArraySetterVM
