import FlowClassStringSplitObserve

/-! A result can be checked only after constructing the array and
    loading its own elements. The input expression can allocate objects
    before the target method is borrowed. Every stage retains its heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def confirm (i : ObjectId) (r : V) (want : Expected) : Code Unit :=
  (sample i).bind fun actual => inspect i r actual want

theorem confirm_effect {w xs i u} (created : Created w xs i u) (r want) :
    Confirms u (confirm i r want) (compare u i r xs want) := by
  obtain ⟨o,node,dense⟩ := unchanged created
  rw [Confirms,confirm,sequence,sampled node dense]
  exact inspect_effect ..

def program (p : Program) : Code Unit :=
  (input p.receiver).bind fun r =>
    (prepare r p.target).bind fun _ =>
      (invoke r p.separator p.limit).bind fun xs =>
        (produce xs).bind fun i => confirm i r p.expected

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ()) t)

def Stages (p : Program) (u : World) :=
  ∃ r h t xs w i, p.receiver.eval initial = some (r,h) ∧
    Borrow h r p.target t ∧ Applied t r p.separator p.limit xs w ∧
    Created w xs i u ∧ Compared u i r xs p.expected

theorem trace_iff {p u} : Trace p u ↔ Stages p u := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,h,first,rest⟩
    obtain ⟨⟨⟩,t,borrow,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨xs,w,called,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨i,out,allocated,seen⟩ := Flow.Runs.bind_iff.mp rest
    rw [Flow.Linear.runs_iff,input_effect] at first
    rw [Flow.Linear.runs_iff,produce_effect,create_iff] at allocated
    obtain ⟨ok,rfl⟩ := (confirm_effect allocated r p.expected).run.mp seen
    exact ⟨r,h,t,xs,w,i,first,borrow_iff.mp
      ((Flow.Linear.Commands.exact_run (prepare_effect ..)).mp borrow),
      invoke_iff.mp called,allocated,compared_iff.mp ok⟩
  · rintro ⟨r,h,t,xs,w,i,first,installed,called,made,seen⟩
    refine ⟨r,h,?_,Flow.Runs.bind_iff.mpr ⟨(),t,?_,Flow.Runs.bind_iff.mpr
      ⟨xs,w,invoke_iff.mpr called,Flow.Runs.bind_iff.mpr ⟨i,u,?_,?_⟩⟩⟩⟩
    · rw [Flow.Linear.runs_iff,input_effect,first]
    · exact (Flow.Linear.Commands.exact_run (prepare_effect ..)).mpr
        (borrow_iff.mpr installed)
    · rw [Flow.Linear.runs_iff,produce_effect,create_iff]
      exact made
    · exact (confirm_effect made r p.expected).run.mpr ⟨compared_iff.mpr seen,rfl⟩

end JsProof.Test262.StringSplit.SplitFlow
