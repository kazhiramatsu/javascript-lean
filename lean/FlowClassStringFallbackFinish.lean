import FlowClassStringFallbackStart

/-! A value test executes two calls with a shared heap. The first
    checks the result and the second checks its own returned length.
    A throw follows the catch path without calling the method again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseFallback.FallbackFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter proto lookup)
open StringScripts.StringFlow (Code OutcomeCode V get get_effect)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff)
open StringSplitOrder (Methods Body ops find invoke)
open StringSplitOrder.OrderFlow (body body_effect source source_iff)
open StringFallbackOrder (Fallback)
open Strings.Entrance (Failure)
variable {i : ObjectId} {ms : Methods} {h t : World}
open Objects.Strings
variable {p : Program} {mode : Bool} {s : Text}

open StringCaseChecks.CasesFlow (resume resume_iff Caught thrownValue)

def guardFor (p : Program) (r b : String) (msg : Text) : StringCaseChecks.Handler :=
  ⟨p.name,[],p.direction,r,b,msg⟩

def verify (mode : Bool) (p : Program) (ms : Methods) : Goal → Code Unit
  | .value expected length =>
    (normal mode p ms).bind fun actual =>
    (expectTrue (Harness.strict (.text actual) (.text expected))).bind fun _ =>
    (normal mode p ms).bind fun second =>
    (Flow.Plan.done (.number (.ofNat second.length)) : Code Datum).bind fun size =>
      expectTrue (Harness.strict size (.number (.ofNat length)))
  | .caught result binder msg =>
    (invocation mode p ms).bind (resume (guardFor p result binder msg) [])

theorem value_iff {n} :
    Runs machine (verify mode p ms (.value s n)) h () t ↔
      ∃ u second, Runs machine (invocation mode p ms) h (.ok s) u ∧
        Harness.strict (.text s) (.text s) = true ∧
        Runs machine (invocation mode p ms) u (.ok second) t ∧
        (Datum.text second).read (.length false) = (Datum.number (.ofNat second.length)).out ∧
        Harness.strict (.number (.ofNat second.length)) (.number (.ofNat n)) = true := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨actual,u,one,rest⟩
    obtain ⟨_,_,test,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨strict,rfl⟩ := (Confirms.test ..).run.mp test
    have same := of_decide_eq_true strict
    injection same with eq
    subst actual
    obtain ⟨second,z,two,last⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,measured,finish⟩ := Runs.bind_iff.mp last
    cases measured
    obtain ⟨length,rfl⟩ := (Confirms.test ..).run.mp finish
    exact ⟨_,second,normal_iff.mp one,strict,normal_iff.mp two,rfl,length⟩
  rintro ⟨_,second,one,test,two,_,length⟩
  exact ⟨_,_,normal_iff.mpr one,.bind ((Confirms.test ..).run.mpr ⟨test,rfl⟩)
    (.bind (normal_iff.mpr two) (.bind .done ((Confirms.test ..).run.mpr ⟨length,rfl⟩)))⟩

theorem caught_iff {result binder} :
    Runs machine (verify mode p ms (.caught result binder s)) h () t ↔
    Runs machine (invocation mode p ms) h (.error (.thrown (thrownValue s))) t ∧
      Caught (guardFor p result binder s) [] t := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,attempt,handled⟩
    obtain ⟨rfl,ok,rfl⟩ := resume_iff.mp handled
    exact ⟨attempt,ok⟩
  rintro ⟨attempt,ok⟩
  exact ⟨_,_,attempt,resume_iff.mpr ⟨rfl,ok,rfl⟩⟩

def program (mode : Bool) (p : Program) : Code Unit :=
  (prepare mode p).bind fun ms => verify mode p ms p.goal

def Execution (mode : Bool) (p : Program) :=
  ∃ z, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program mode p) (initialAt mode p)) (Flow.VM.start (.done ()) z)

theorem execution_iff : Execution mode p ↔
    ∃ h ms z, Runs machine (prepare mode p) (initialAt mode p) ms h ∧
      Runs machine (verify mode p ms p.goal) h () z := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨ms,h,made,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    exact ⟨h,ms,_,made,last⟩
  exact fun ⟨_,_,z,made,last⟩ => ⟨z,Flow.VM.execution_iff.mpr (.bind made last)⟩

end JsProof.Test262.StringCaseFallback.FallbackFlow
