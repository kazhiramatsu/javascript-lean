import FlowClassArrayForwardDispatch

/-! Every recorded callback can be replayed through the actual
    closure body. The receiver comes from the caller's arguments
    object and entry records a fresh arguments object for this call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

theorem callback_visit {strict i h t log seen fn kind arg res}
    (path : Runs (runtime strict) (dispatch strict i (.callback fn kind arg)) ⟨h,log⟩ res ⟨t,seen⟩) :
    ∃ events : Log, seen = events.reverse ++ log ∧
      ∀ event c, event ∈ events → event.call = some c →
        ∃ q : ArrayCallback.Loop State, ∃ s x prior exit after,
          q.receiver = i ∧ q.request = ⟨kind,.object i,.object fn.id,arg⟩ ∧
          ArrayCallback.Arguments q s event.index x c ∧
          (∀ previous, Runs (runtime strict) (.send (fn,c)) ⟨prior,previous⟩
            (Flow.Observation.exit id exit) ⟨after,previous⟩) ∧
          ∃ e entry, FrameScripts.Enters strict prior c e entry ∧
            FrameScripts.history after =
              (e :: prior.extra.entered,e.arguments :: prior.extra.arguments) := by
  obtain ⟨tr,exec,_,_,_,_,eq⟩ := callback.mp path
  refine ⟨tr.events,eq,?_⟩
  intro event c logged sent
  obtain ⟨q,req,⟨boxed,box⟩,s,x,prior,⟨exit,after⟩,args,applied⟩ :=
    FrameScripts.visited exec logged sent
  have receiver : q.receiver = i := by
    change some (Objects.Completion.normal i,h) = _ at box
    cases box
    rfl
  exact ⟨q,s,x,prior,exit,after,receiver,req,args,
    fun previous => (FrameComposition.entry_iff previous).mpr applied,applied.logged⟩

theorem method_read {strict fs m which h c t log seen}
    (ran : Runs (runtime strict) (call strict fs m which) ⟨h,log⟩ c ⟨t,seen⟩) (hooks : Calls State) :
    Objects.get hooks h ArrayScripts.arrayProto which.key (.object ArrayScripts.arrayProto)
      h.nodes.length = some (.normal (.object which.slot),h) :=
  ((invocation log).mp ⟨seen,ran⟩).identity hooks

end JsProof.Test262.ForwardScripts.ForwardFlow
