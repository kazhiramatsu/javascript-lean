import FlowClassRegExpClosureObserve

/-! The resolved receiver and operand evaluation determine the call. Its conversion and property callbacks observe the post-argument heap, with the method registry unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

abbrev CallsPlan := Frame → ObjectId → V → OutcomeCode V

def Implements (p : CallsPlan) (spec : Semantics) :=
  ∀ {x i arg out t}, Runs machine (p x i arg) x.heap out t ↔ spec x i arg (out,t)

def applyPlan (k : RegExpProtocol.Kind) (p : CallsPlan) (r : Request) (g : Observation) :
    ScriptCode Unit := .read fun x =>
  fetch (Base.id top x.heap (.named r.name)) fun i => heap.embed <|
  (path (r.path k i)).bind fun _ =>
  (value top r.input).bind fun arg => .read fun h =>
    (p {x with heap := h} i arg).bind (inspect g)

theorem apply_iff {p : CallsPlan} {spec : Semantics} (ok : Implements p spec) {k x r g y} :
    Runs machine (applyPlan k p r g) x () y ↔ Applied k spec x r g y := by
  rw [applyPlan,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨i,found,invocation⟩
    obtain ⟨t,ran,rfl⟩ := heap.frame.mp invocation
    obtain ⟨_,a,looked,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨resolved,eq⟩ := (path_effect _ _).run.mp looked
    subst a
    obtain ⟨arg,h,eval,next⟩ := Runs.bind_iff.mp next
    rw [Flow.Linear.runs_iff,value_effect] at eval
    obtain ⟨out,u,called,checked⟩ := Runs.bind_iff.mp (Runs.read_iff.mp next)
    exact ⟨i,arg,h,(out,u),t,found,resolves.mp resolved,eval,ok.mp called,inspect_iff.mp checked,rfl⟩
  rintro ⟨i,arg,h,⟨out,u⟩,t,found,resolved,eval,called,checked,rfl⟩
  refine ⟨i,found,heap.frame.mpr ⟨t,Runs.bind_iff.mpr
    ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr resolved,rfl⟩,
      Runs.bind_iff.mpr ⟨arg,h,?_,Runs.read_iff.mpr (Runs.bind_iff.mpr
        ⟨out,u,ok.mpr called,inspect_iff.mpr checked⟩)⟩⟩,rfl⟩⟩
  rw [Flow.Linear.runs_iff,value_effect]
  exact eval

end JsProof.Test262.RegExpClosures.ClosureFlow
