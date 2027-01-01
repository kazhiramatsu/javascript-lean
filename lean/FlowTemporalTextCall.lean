import FlowTemporalTextInput
import FlowTemporalTextObserve

/-!
One call exposes the actual answer. The receiver and any bag are ready
before the path is checked. Conversion, computation, result allocation
and the source assertions observe successive states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (test_step)
open TemporalWorld (path path_step)

def request (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalText.Program)
    (i : ObjectId) (e : TemporalText.Example) : Code S Answers :=
  (enter r i e p.action).bind fun base =>
    seq (path strict {} r.root r.fn p.action.site.target) <|
    seq (ensure (r.calls r.fn)) <|
    (input p e base).bind fun v =>
      seq (convert strict r v p.action base) <|
      (perform p.action v base).bind fun out =>
        seq (finish r out.first) (seq (assertResults p e out) (.done out))

theorem request_iff : Runs sys (request strict r p i e) w out t ↔
    ∃ m u v base, Call strict r p i e w m u t v base out := by
  rw [request,Runs.bind_iff]
  constructor
  · rintro ⟨base,m,entry,next⟩
    obtain ⟨resolved,step⟩ := path_step.mp next
    obtain ⟨fn,step⟩ := test_step.mp step
    obtain ⟨v,_,got,step⟩ := Runs.bind_iff.mp step
    obtain ⟨tuple,bound,parsed,rfl⟩ := input_iff.mp got
    obtain ⟨u,made,step⟩ := seq_iff.mp step
    obtain ⟨ans,_,actual,step⟩ := Runs.bind_iff.mp step
    obtain ⟨value,valid,rfl⟩ := perform_iff.mp actual
    obtain ⟨_,endValue,step⟩ := seq_iff.mp step
    obtain ⟨_,asserted,done⟩ := seq_iff.mp step
    obtain ⟨checked,rfl⟩ := results_iff.mp asserted
    cases done
    have passed : Passed p e v base out := ⟨tuple,parsed,bound,value,valid,checked⟩
    exact ⟨m,u,v,base,resolved,fn,enter_iff.mp entry,passed,convert_iff.mp made,
      finish_iff.mp endValue,fun _ h => passed.second h⟩
  · rintro ⟨m,u,v,b,h⟩
    have proof := h.passed
    refine ⟨b,m,enter_iff.mpr h.entered,path_step.mpr ⟨h.resolved,test_step.mpr ⟨h.fn,?_⟩⟩⟩
    refine Runs.bind (input_iff.mpr ⟨proof.tuple,proof.bound,proof.parsed,rfl⟩) ?_
    refine seq_iff.mpr ⟨u,convert_iff.mpr h.converted,?_⟩
    refine Runs.bind (perform_iff.mpr ⟨proof.answer,proof.valid,rfl⟩) ?_
    exact seq_iff.mpr ⟨_,finish_iff.mpr h.returned,seq_iff.mpr ⟨_,
      results_iff.mpr ⟨proof.assertion,rfl⟩,.done⟩⟩

theorem request_trace : Trace (request strict r p i e) w out t ↔
    ∃ m u v base, Call strict r p i e w m u t v base out := trace_iff.trans request_iff

theorem request_preserves {m : World S} (h : Call strict r p i e w m u t v b out) :
    w.extendsHeap t :=
  World.append (enter_preserves h.entered)
    (World.append (convert_preserves h.converted) (finish_preserves h.returned))

theorem helper_observed {fn xs} (ok : Trace (request strict r p i e) w out t)
    (helper : p.first = .helper fn xs) (hit : out.first = .value v) :
    ∃ j, t.internal j = some v.payload ∧ Ready r t v.payload.family j ∧
      TemporalHelpers.Matches v.payload fn xs := by
  obtain ⟨_,_,_,_,h⟩ := request_trace.mp ok
  have actual := h.returned
  rw [hit] at actual
  cases actual with
  | value created =>
    obtain ⟨j,_,ready,known⟩ := created.readable
    exact ⟨j,known,ready,h.passed.helper helper hit⟩

end JsProof.Test262.TemporalTextComposition
