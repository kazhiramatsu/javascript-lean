import JModelModuleLogic
import JModelModuleOnceReactions
import JModelModuleOnceCache

/-!
Split the host publications by originating client. Check the actual
shared counter at the assertion and thread its result through each
continuation. Only the outer lane can report completion to the harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceDone

attribute [local congr] ModuleLogic.witness
open Test262 Test262.DynamicOnce
open ModuleDynamic (returned)
open Flow.Linear (machine Code fetch)
variable {k : Profile} {name : String} {p : Client} {w : World}
  {a b : Schedule} {ids : List Address} {events : List (Address × Async.Outcome)}
  {outer : Bool} {r : DynamicOnce.Report}

def assertion (p : Client) : Code World Bool :=
  .read fun w => fetch (DynamicOnce.assertion w p) Flow.Plan.done

theorem assertion_iff {passed} :
    Flow.Runs machine (assertion p) w passed w ↔ DynamicOnce.assertion w p = some passed := by
  rw [assertion,Flow.Runs.read_iff]
  cases DynamicOnce.assertion w p with
  | none => constructor <;> intro h <;> cases h
  | some b => simp [fetch,Flow.Runs.done_iff]

def Lane (p : Client) (w : World) (events : List (Address × Async.Outcome))
    (outer : Bool) (a : Schedule) (r : DynamicOnce.Report) :=
  project outer events = (positions outer a).map reply ∧
    ∃ result, Flow.Runs machine (assertion p) w result w ∧ OnceReactions.Sequence outer result a r

theorem lane_iff : Lane p w events outer a r ↔ CompletedLane p w events outer a r := by
  simp only [Lane,assertion_iff,OnceReactions.sequence_iff]
  exact ⟨fun ⟨x,y⟩ => ⟨x,y⟩,fun h => ⟨h.input,h.actual⟩⟩

def Finished (k : Profile) (p : Client) (w : World)
    (events : List (Address × Async.Outcome)) (a b : Schedule) :=
  w.listeners = (if k.internal then [true,false] else [true]) ∧
    (∃ r, Lane p w events true a r ∧ r.notices = [returned] ∧
      r.state.unhandled = [] ∧ r.state.queue = []) ∧
    if k.internal then
      ∃ r, Lane p w events false b r ∧ r.notices = [] ∧
        r.state.unhandled = [] ∧ r.state.queue = []
    else project false events = []

theorem finished_iff : Finished k p w events a b ↔ Done k p w events a b := by
  simp only [Finished,lane_iff]
  exact ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun h => ⟨h.order,h.outer,h.innerChain⟩⟩

def Served (k : Profile) (name : String) (p : Client) (w : World)
    (a b : Schedule) (ids : List Address) :=
  OnceCache.Deliver p name (some w) (loaded w) ids (ids.map reply) (loaded w) ∧
    ids.length = k.count ∧ Finished k p w (ids.map reply) a b

theorem served_iff (h : OnceCache.Eval k name p w) :
    Served k name p w a b ids ↔ DynamicOnce.Complete k name p w a b ids := by
  rw [Served,OnceCache.drain_iff h,finished_iff]
  exact ⟨fun ⟨x,y,z⟩ => ⟨x,rfl,rfl,y,z⟩,fun d => ⟨d.published,d.count,d.clean⟩⟩

theorem complete (path : Modules.Parse.ascii p.path = some name)
    (h : Effects k name p w) (order : Answers k a b ids) :
    Served k name p w a b ids :=
  ⟨OnceCache.unchanged path w _ _,order.count,finished_iff.mpr (h.done order)⟩

end JsProof.JSCert.Registered.OnceDone
