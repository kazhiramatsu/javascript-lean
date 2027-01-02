import FlowClassStringTagCache
import FlowClassStringRawScan
import FlowClassStringConvert
import FlowClassConfirm
import FlowClassOrdinaryGet
import FlowClassLinearFallback
import Test262StringRawTag

/-! Ordinary access to frozen arrays and primitive text conversion. The tag itself is resolved before constructing its arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawTag.TagFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine fetch insist Cell expectTrue Confirms)
open TemplateValues (Literal)
open TemplateValues
open PrimitiveHome (key)

open Flow.OrdinaryAccess (Dispatcher Dispatches get get_iff)
open Flow.Linear (effect_of_implements)

def heap : Cell Template.State (Heap Unit) where
  get := Template.State.heap
  put w h := {w with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def reject : Dispatcher Unit Empty Empty := fun _ _ _ => .done .typeError

theorem rejects : Dispatches machine reject inaccessible := by
  intro fn v args
  exact Flow.Effect.Implements.done _

def methods : Flow.JoinSchedule.Methods Unit Empty Empty where
  base := {
    box := fun _ => .blocked "expected an object"
    get := fun i k => .read fun h => get reject i k (.object i) h.nodes.length
    has := fun i k => .read fun h =>
      (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun d => .done (.normal d.isSome)
    convert := fun v => fetch (numeric v) fun n => .done (.normal n) }
  text := Flow.PatternActions.codec StringScripts.codec.asText

theorem models : Flow.JoinSchedule.Models machine methods ops := by
  refine ⟨?_,fun v => Flow.PatternActions.codec_iff StringScripts.codec.asText v⟩
  constructor
  · intro v; exact Flow.Effect.Implements.blocked _
  · intro i k h out t
    rw [methods,Flow.Runs.read_iff]
    exact get_iff rejects i k _ h.nodes.length
  · intro i k h out t
    rw [Flow.Linear.runs_iff,methods,effect,sequence,effect_of_implements
      (Flow.OrdinaryAccess.lookup_iff ..)]
    change _ ↔ (search h i k h.nodes.length).map (fun hit => (.normal hit.isSome,h)) = some (out,t)
    cases search h i k h.nodes.length <;> rfl
  · intro v h out t
    rw [Flow.Linear.runs_iff]
    change effect (fetch (numeric v) fun n => .done (.normal n)) h = some (out,t) ↔
      (numeric v).map (fun d => (.normal d,h)) = some (out,t)
    cases numeric v <;> rfl

def read (i : ObjectId) (k : Key) (j : ObjectId) : Code (Heap Unit) Unit :=
  (get reject i k (.object i) 1).bind fun result =>
    expectTrue (decide (result = .normal (.object j)))

theorem known {h i k j}
    (ok : Get inaccessible h i k (.object i) 1 (.normal (.object j),h)) :
    Runs machine (read i k j) h () h :=
  Runs.bind_iff.mpr ⟨_,_,(get_iff rejects ..).mpr (Objects.get_iff.mp ok),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def resolve : Code Template.State Unit :=
  heap.embed ((read 34 (key "String") 35).bind fun _ => read 35 Objects.StringRaw.rawKey 40)

theorem resolved {w n} (valid : Ready w n) : Runs machine resolve w () w := by
  obtain ⟨_,a,b,_⟩ := valid.selected
  exact (Cell.frame heap).mpr ⟨w.heap,Runs.bind_iff.mpr ⟨_,_,known a,known b⟩,rfl⟩

end JsProof.Test262.StringRawTag.TagFlow
