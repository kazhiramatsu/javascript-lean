import FlowClassReservedCall
import Test262ComputedReserved
import FlowRun

/-! The script value uses the previous directive completion when a
    declaration contributes no value. The declaration heap and final
    invocation heap are both available at execution boundaries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedReserved.ReservedFlow
open Values Objects Classes.ClassFlow
open Objects.Properties (define define_iff rejected_iff)
open Classes (Store)
open ComputedOrder (Frame)
open ComputedOrder.OrderFlow (unpack repack)
open Flow (Runs)

variable {h t : Store} {f : Frame}
variable {p : Program} {strict : Bool} {answer : Completion}

def compile (strict : Bool) (p : Program) : ProgramStep (Completion × Datum) :=
  (start p.binding).bind fun f =>
  (members f (others p.items)).bind fun e =>
  .read fun afterClass =>
  (observe f p.test e).bind fun _ =>
  .done (e.report afterClass,(finalExpression p.test <|> prior strict).getD .undef)

def Execution (strict : Bool) (p : Program) (answer : Completion) (t : Store) :=
  Flow.VM.Trace expand (Flow.VM.start (compile strict p) Classes.empty)
    (Flow.VM.start (.done (answer,completion strict p.test)) t)

theorem execution_iff : Execution strict p answer t ↔
    ∃ f h, ∃ e : Exit, ∃ u, ComputedReserved.start p.binding = some (f,h) ∧
      Evaluation f h (others p.items) (e.report u) ∧ e.report u = answer ∧
      Runs machine (observe f p.test e) u () t ∧
      (finalExpression p.test <|> prior strict).getD .undef = completion strict p.test := by
  rw [Execution,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,more⟩
    obtain ⟨_,_,defined,more⟩ := Runs.bind_iff.mp more
    obtain ⟨⟨⟩,_,seen,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp more)
    obtain ⟨⟨same,value⟩,rfl⟩ := (and_congr_left fun _ => pair_iff).mp (Runs.done_iff.mp last)
    exact ⟨_,_,_,_,start_iff.mp init,members_iff.mp defined,same,seen,value⟩
  · rintro ⟨_,_,_,_,init,defined,rfl,seen,value⟩
    exact ⟨_,_,start_iff.mpr init,Runs.bind_iff.mpr
      ⟨_,_,members_iff.mpr defined,Runs.read_iff.mpr (Runs.bind_iff.mpr
        ⟨(),_,seen,Runs.done_iff.mpr ⟨pair_iff.mpr ⟨rfl,value⟩,rfl⟩⟩)⟩⟩

theorem unique {other} (one : Execution strict p answer h) (two : Execution strict p other t) :
    answer = other ∧ h = t := by
  obtain ⟨eq,same⟩ := (Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)
  exact ⟨congrArg Prod.fst eq,same⟩

theorem effects_iff : (∃ answer t, Execution strict p answer t) ↔
    Effects p ∧ (finalExpression p.test <|> prior strict).getD .undef = completion strict p.test := by
  constructor
  · rintro ⟨_,_,ran⟩
    obtain ⟨_,_,_,_,init,defined,_,seen,value⟩ := execution_iff.mp ran
    exact ⟨⟨_,_,_,init,defined,observe_iff.mp ⟨_,seen⟩⟩,value⟩
  · rintro ⟨⟨f,h,result,init,defined,ok⟩,value⟩
    obtain ⟨e,u,rfl⟩ : ∃ e : Exit, ∃ u, e.report u = result := by
      cases result with
      | normal => exact ⟨.normal,_,rfl⟩
      | typeError => exact ⟨.denied,_,rfl⟩
    obtain ⟨_,seen⟩ := (observe_iff (e := e)).mpr ok
    exact ⟨_,_,execution_iff.mpr ⟨f,h,e,u,init,defined,rfl,seen,value⟩⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ∃ answer t, Execution strict p answer t

theorem pass_iff {src} : Pass strict src ↔ ComputedReserved.Pass strict src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,ok⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mpr ok⟩

end JsProof.Test262.ComputedReserved.ReservedFlow
