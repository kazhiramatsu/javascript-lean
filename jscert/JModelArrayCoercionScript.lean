import JModelArrayCoercionReport
import FlowSeries

/-!
Every trial returns a concrete heap to the next setup. The reusable
boundaries include a second join when the first assertion operand was
an array's toString, as well as allocation and catch of an exception.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.ArrayCoercion (Memory Trial Steps chars typeError typeProto)
open ArrayLengthVM (Run)
open Flow.Linear (machine effect Code)
open Flow (Runs)
open Flow.ObjectEffect (inspect inspect_iff)
variable {h u t : Memory} {x : Trial} {xs ys : List Trial}

def trial (x : Trial) : Code Memory Unit :=
  (setup x).bind fun request =>
  (call request.1 request.2).bind fun result =>
  (observe request.1 x.expect result).bind fun _ =>
  inspect fun u => decide (u.extra.log = x.order)

theorem phases : Runs machine (trial x) h () t ↔
    ∃ i g a out, Runs machine (setup x) h (i,g) a ∧
      Run (call i g) a out ∧ Runs machine (observe i x.expect out.1) out.2 () t ∧
      t.extra.log = x.order := by
  rw [trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,g⟩,a,start,rest⟩
    obtain ⟨result,w,called,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨⟨⟩,v,test,order⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨equal,rfl⟩ := inspect_iff.mp order
    exact ⟨i,g,a,(result,w),start,Flow.VM.execution_iff.mpr called,test,of_decide_eq_true equal⟩
  · rintro ⟨i,g,a,⟨result,w⟩,start,called,test,order⟩
    exact ⟨(i,g),a,start,Flow.Runs.bind_iff.mpr ⟨result,w,Flow.VM.execution_iff.mp called,
      Flow.Runs.bind_iff.mpr ⟨(),_,test,inspect_iff.mpr ⟨decide_eq_true order,rfl⟩⟩⟩⟩

theorem step_iff : Runs machine (trial x) h () t ↔ ArrayCoercion.Step h x t := by
  rw [phases]
  constructor
  · rintro ⟨i,g,a,⟨status,z⟩,init,run,seen,order⟩
    exact ⟨⟨⟨a,i,g⟩,ready_iff.mp init,(status,z),called_iff.mp run,observe_iff.mp seen⟩,order⟩
  · rintro ⟨⟨⟨a,i,g⟩,init,⟨status,z⟩,ran,seen⟩,order⟩
    exact ⟨i,g,a,(status,z),ready_iff.mpr init,called_iff.mpr ran,observe_iff.mpr seen,order⟩

theorem stepped_iff : ArrayCoercion.step h x = some t ↔ Runs machine (trial x) h () t := by
  rw [step_iff]
  refine ⟨ArrayCoercion.stepped,?_⟩
  rintro ⟨⟨⟨a,i,g⟩,init,out,ran,test⟩,order⟩
  rw [ArrayCoercion.step,prepared_iff.mpr (ready_iff.mpr init)]
  dsimp only [Bind.bind,Option.bind]
  rw [call_iff.mpr (called_iff.mpr ran)]
  dsimp only [Option.bind]
  rw [conclude_iff.mpr test]
  dsimp only [Option.bind]
  rw [guarded (decide_eq_true order)]
  rfl

def Trace (h : Memory) (xs : List Trial) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile trial xs) h)
    (Flow.VM.start (.done ()) t)

theorem cons : Trace h (x::xs) t ↔
    ∃ u, Runs machine (trial x) h () u ∧ Trace u xs t :=
  (Flow.VM.execution_iff.trans Flow.Series.cons).trans
    (exists_congr fun _ => and_congr Iff.rfl Flow.VM.execution_iff.symm)

theorem sequence_iff : Trace h xs t ↔ Steps h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Trace,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Steps.stop,fun s => by cases s;rfl⟩
  | cons x rest ih =>
    rw [cons]
    constructor
    · rintro ⟨_,step,more⟩
      exact .more (step_iff.mp step) (ih.mp more)
    · intro steps
      cases steps with
      | more step tail => exact ⟨_,step_iff.mpr step,ih.mpr tail⟩

theorem at_trial (ok : Trace h (xs ++ x :: ys) t) :
    ∃ before i g a out after,
      Trace h xs before ∧ Runs machine (setup x) before (i,g) a ∧
      Run (call i g) a out ∧ Runs machine (observe i x.expect out.1) out.2 () after ∧
      after.extra.log = x.order ∧ Trace after ys t := by
  obtain ⟨before,pre,rest⟩ := Flow.Series.trace_append.mp ok
  obtain ⟨after,step,last⟩ := cons.mp rest
  obtain ⟨i,g,a,out,start,ran,test,order⟩ := phases.mp step
  exact ⟨before,i,g,a,out,after,pre,start,ran,test,order,last⟩

theorem repeat_join (ok : Trace h (xs ++ x :: ys) t) (compare : x.expect = .agrees) :
    ∃ before i g a s first second, Trace h xs before ∧
      Runs machine (setup x) before (i,g) a ∧ Run (call i g) a (.normal (chars s),first) ∧
      Run (call i (.join .undef)) first (.normal (chars s),second) ∧
      second.extra.log = x.single ++ x.single ∧ Trace second ys t := by
  obtain ⟨before,i,g,a,⟨r,f⟩,u,pre,start,ran,seen,order,last⟩ := at_trial ok
  rw [compare] at seen
  rw [Trial.order,compare] at order
  cases observe_iff.mp seen with
  | agrees other => exact ⟨before,i,g,a,_,f,u,pre,start,ran,called_iff.mpr other,order,last⟩

theorem caught (ok : Trace h (xs ++ x :: ys) t) {test : Bool}
    (bad : x.expect = .typeError test) :
    ∃ before i g a first j after, Trace h xs before ∧
      Runs machine (setup x) before (i,g) a ∧ Run (call i g) a (.typeError,first) ∧
      typeError first = (j,after) ∧ first.node j = none ∧
      after.node j = some {prototype:=some typeProto} ∧
      after.extra = first.extra ∧ first.extra.log = x.single ∧ Trace after ys t := by
  obtain ⟨before,i,g,a,⟨r,f⟩,u,pre,start,ran,seen,order,last⟩ := at_trial ok
  rw [bad] at seen
  rw [Trial.order,bad] at order
  cases observe_iff.mp seen with
  | typeError made =>
    cases made
    exact ⟨before,i,g,a,f,_,_,pre,start,ran,rfl,f.allocate_fresh {prototype:=some typeProto},
      f.node_allocate {prototype:=some typeProto},rfl,order,last⟩

end JsProof.JSCert.Registered.ArrayConversionVM
