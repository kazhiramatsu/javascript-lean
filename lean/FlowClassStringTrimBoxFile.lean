import FlowClassStringTrimBoxInput

/-! The final readback is linked to the receiver identity from the first expression. Conversion, trimming and the checks run in order on the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimBox.BoxFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open StringTrim (initial trim)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff again again_iff readback_iff compare_iff)
open StringCreation.CreationFlow (call call_iff)

def program (p : Program) : Code Unit :=
  (receiver p).bind fun x =>
  (StringTrim.TrimFlow.compare x p.expected).bind fun _ => again x p.again

def Trace (p : Program) (w : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ()) w)

theorem trace_iff {p w} : Trace p w ↔ ∃ v h t, Prepared p v h ∧
    StringTrim.Trimmed StringCalls.ops h v p.expected t ∧ StringTrim.Readback t v p.again w := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨v,h,made,rest⟩
    obtain ⟨_,t,compared,read⟩ := Runs.bind_iff.mp rest
    exact ⟨v,h,t,receiver_iff.mp made,compare_iff.mp compared,again_iff.mp read⟩
  rintro ⟨v,h,t,made,compared,read⟩
  exact ⟨v,h,receiver_iff.mpr made,.bind (compare_iff.mpr compared) (again_iff.mpr read)⟩

theorem exact_trace {p w} : Trace p w ↔ execute p = some w := by
  rw [trace_iff,execute]
  constructor
  · rintro ⟨v,h,t,made,compared,read⟩
    exact Assign.bind_some_iff.mpr ⟨(v,h),prepared_iff.mpr made,Assign.bind_some_iff.mpr
      ⟨t,StringTrim.TrimFlow.examine_iff.mpr compared,readback_iff.mpr read⟩⟩
  intro done
  obtain ⟨⟨v,h⟩,made,rest⟩ := Assign.bind_some_iff.mp done
  obtain ⟨t,checked,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨v,h,t,prepared_iff.mp made,StringTrim.TrimFlow.examine_iff.mp checked,readback_iff.mp last⟩

def Complete (p : Program) := ∃ w, Trace p w

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨w,run⟩
    obtain ⟨v,h,t,built,cut,seen⟩ := trace_iff.mp run
    exact ⟨v,h,t,w,built,cut,seen⟩
  rintro ⟨v,h,t,w,built,cut,seen⟩
  exact ⟨w,trace_iff.mpr ⟨v,h,t,built,cut,seen⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringTrimBox.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringTrimBox.BoxFlow
