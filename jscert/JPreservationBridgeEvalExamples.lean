import JPreservationBridgeEvalLink
import JPreservationBridgeSoloExamples
import JPreservationBridgeExamples

/-! Synthetic assertions. Preserve the distinction between an empty
script slot and an explicit undefined, and the actual observable
difference when the script retains a previous value. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
open Concrete Total Total.Heap Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Assertion Observation Scalar)
open Local (evalStart evalCaller evalAddress eval_state eval_context_ok eval_alloc configure)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {file : Prog} {strict : Bool} {a : Assertion} {obs : Observation}
  {o executed : Out} {f g : Fragment} {tests : List Assertion} {events : List Observation}

theorem empty_demo (all : Projectors) (cfg : Input) (strict : Bool) :
    ∃ obs file script eval, SoloPairing cfg strict slotDemo obs (.emptyIf (.number 9)) file script ∧
      Replay cfg strict slotDemo file script eval ∧ script.val.atN 1 ≠ encode obs.raw ∧
      (eval.val.atN 1).atN 1 = scalar obs.actual := by
  obtain ⟨obs,_,file,o,_,link,different,same⟩ := distinct_slots (all cfg) strict
  obtain ⟨actual,run⟩ := solo (cfg := cfg) (strict := strict) all
    (a := slotDemo) (file := file) (o := o) (obs := obs) ⟨_,link⟩
  exact ⟨obs,file,o,actual,link,run,different,run.observed.trans same⟩

theorem edition_demo (all : Projectors) (cfg : Input) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict demoSource) demoCases events target ∧
      (∃ obs file o exec, events[0]? = some obs ∧
        withPrior.relates cfg strict demoLeft obs file o ∧
        Replay cfg strict demoLeft file o exec ∧
        (exec.val.atN 1).atN 1 ≠ scalar demoLeft.expected) ∧
      (∃ obs file o exec, events[1]? = some obs ∧
        withPrior.relates cfg strict demoRight obs file o ∧
        Replay cfg strict demoRight file o exec ∧
        (exec.val.atN 1).atN 1 = scalar demoRight.expected) := by
  obtain ⟨events,target,ready,⟨u,_,_,file,o,atU,left,ne⟩,⟨w,_,_,next,p,atW,right,eq⟩⟩ :=
    demo_checked (all cfg) strict
  have l : withPrior.relates cfg strict demoLeft u file o := ⟨_,_,left⟩
  have r : withPrior.relates cfg strict demoRight w next p := ⟨_,_,right⟩
  obtain ⟨lx,runL⟩ := prior all l
  obtain ⟨rx,runR⟩ := prior all r
  exact ⟨events,target,ready,⟨u,file,o,lx,atU,l,runL,by rw [runL.observed]; exact ne⟩,
    w,next,p,rx,atW,r,runR,runR.observed.trans eq⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
