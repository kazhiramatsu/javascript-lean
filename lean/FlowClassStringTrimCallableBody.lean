import FlowClassStringFunctionPort
import FlowClassStringLoopCall
import Test262StringTrimCallable

/-! Run trim on the fresh callable and check typeof. The host text is retained in the conversion event and the resulting text comes only from the trim operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimCallable.CallableFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringFunctionText (ops start fn prototype heap)
open StringFunctionText.FunctionFlow (engine models declares)
open StringCalls.LoopFlow (fixed)
open StringTrim.TrimFlow (borrow borrow_iff)

def ready : Code ObjectId :=
  StringOverride.OverrideFlow.allocate.bind fun ids =>
    borrow.bind fun _ => .done ids.1

theorem prepared : Runs machine ready start fn heap :=
  .bind declares (.bind (borrow_iff.mpr (StringTrim.loaned rfl)) .done)

def inspect (p : Program) (tr : Strings.Trace State) : Code Unit :=
  match tr.result with
  | .normal (.text output) =>
    (StringCreation.CreationFlow.kind (.primitive (.text output))).bind fun tag =>
      expectTrue (Harness.same (.text tag) (.text p.expected))
  | _ => .blocked "non-string trim result"

def operation (s : Text) (i : ObjectId) :=
  Flow.StringPlan.compile (engine s) (ops s) (StringTrim.method.plan (.object i) [])

def program (p : Program) (s : Text) : Code (Strings.Trace State) :=
  ready.bind fun i =>
  (operation s i).bind fun tr =>
  (inspect p tr).bind fun _ => .done tr

def Trace (p : Program) (s : Text) : Prop :=
  ∃ output, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p s) start)
    (Flow.VM.start (.done ⟨.normal (.text output),heap,[.text (.object fn) (.normal s)]⟩) heap)

theorem trace_iff {p s} : Trace p s ↔ Returns p s := by
  constructor
  · rintro ⟨output,trace⟩
    obtain ⟨i,h,alloc,tail⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨rfl,rfl⟩ := fixed prepared alloc
    obtain ⟨tr,t,made,observed⟩ := Runs.bind_iff.mp tail
    obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp observed
    cases done
    obtain ⟨ran,rfl⟩ := (Flow.StringPlan.run_iff (models s)).mp made
    obtain ⟨tag,w,kind,last⟩ := Runs.bind_iff.mp read
    cases kind
    obtain ⟨same,_⟩ := (Confirms.test ..).run.mp last
    obtain ⟨_,_,_,valid,result,events⟩ := Form.normal_iff.mp (Strings.run_iff.mpr ran)
    cases events
    have text := Form.output result valid
    cases result with
    | trim cut => exact ⟨output,_,ran,cut,text,rfl,same⟩
  rintro ⟨out,tag,ran,_,_,read,same⟩
  change some (Assignments.ascii "string") = some tag at read
  cases read
  exact ⟨out,Flow.VM.execution_iff.mpr (.bind prepared
    (.bind ((Flow.StringPlan.run_iff (models s)).mpr ⟨ran,rfl⟩)
      (.bind (.bind .done ((Confirms.test ..).run.mpr ⟨same,rfl⟩)) .done)))⟩

end JsProof.Test262.StringTrimCallable.CallableFlow
