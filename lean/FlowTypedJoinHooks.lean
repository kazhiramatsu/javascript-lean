import FlowTypedJoinRun
import FlowTypedStorageRead
import FlowTypedTransferConvert
import FlowClassStringConvert
import Test262TypedJoinLoop

/-! The witness used for the length may be older than the snapshot
used on reads. Conversion methods dispatch through the ordinary
getter and call paths, with the Test262 codec on primitive values. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinComposition
open TypedJoin
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text}
open Flow.Effect (Implements)
open TypedTransferPlans (methods methods_ok coercion)
variable {fire : Dispatcher S Empty Empty} {fn : Objects.Calls S}

def indexed (a : Snapshot) : Flow.IndexSearch.Methods S Empty Empty where
  box _ := .blocked "boxing unavailable"
  get i k := TypedStorage.read (fun _ _ _ t => (.typeError,t)) a k (.object i) 1
  has _ _ := .blocked "has unavailable"
  convert _ := .blocked "offset unavailable"

theorem indexed_iff (a : Snapshot) :
    Flow.IndexSearch.Models (S:=S) machine (indexed a) (base a) := by
  constructor
  · intro _; exact Implements.blocked _
  · intro i key h out t
    rw [Flow.Linear.runs_iff]
    exact (congrArg (· = some (out,t)) (TypedStorage.read_effect
      (fun _ _ _ t => (.typeError,t)) a key (.object i) 1 h)).to_iff
  · intro _ _; exact Implements.blocked _
  · intro _; exact Implements.blocked _

def schedule (fire : Dispatcher S Empty Empty) (test : V → Bool)
    (fn : Objects.Calls S) (a : Snapshot) : Flow.JoinSchedule.Methods S Empty Empty where
  base := indexed a
  text := Flow.PatternActions.text (methods fire test) (strings (coercion fn test))

theorem models (ok : Dispatches machine fire fn) (test : V → Bool) (a : Snapshot) :
    Flow.JoinSchedule.Models machine (schedule fire test fn a) (ops (coercion fn test) a) :=
  ⟨indexed_iff a,fun v => Flow.PatternActions.text_iff
    (ops:=strings (coercion fn test)) (methods_ok ok test) v⟩

theorem joined (ok : Dispatches machine fire fn) (test : V → Bool) {h t : Heap S} :
    Trace (Flow.TypedJoining.invoke (schedule fire test fn a) w v) h out t ↔
      Objects.TypedArrays.Join.Joined (ops (coercion fn test) a) w h v (out,t) :=
  Flow.TypedJoining.trace (models ok test a)

end JsProof.Test262.TypedJoinComposition
