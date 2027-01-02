import FlowParameterScopeRun
import Test262ParameterScope

/-!
A complete program has one activation followed by ordered observations
on the post-call store. Validity is the original static precondition.
The trace determines every field of the report and the final store.
Both Script modes retain the original lexer and parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}
open ParameterScope (Target Member Ticket Ledger arguments heap host key collect Dispatch)
variable {target : Target} {arg : Option Datum} {ticket : Ticket}
open ParameterScope (Initial Evaluated Prepared Status)
variable {p : ParameterScope.Program}
open ParameterScope (Report Executed Check writeLater)
variable {out : Report}

open ParameterScope (lexAll parse)

def evaluate (p : ParameterScope.Program) :=
  (run p).bind fun report => (verify p.checks).bind fun _ => .done report

theorem evaluate_iff : Trace (evaluate p) {} out t ↔
    Executed p out ∧ ParameterScope.AllObserved out.final p.checks ∧ out.final = t := by
  rw [evaluate,bind_iff]
  constructor
  · rintro ⟨r,mid,ran,rest⟩
    obtain ⟨exec,rfl⟩ := run_iff.mp ran
    obtain ⟨last,checked,done⟩ := then_iff.mp rest
    obtain ⟨_,rfl⟩ := verify_iff.mp checked
    obtain ⟨rfl,eq⟩ := done_iff.mp done
    exact ⟨exec,checks_iff.mp checked,eq⟩
  · rintro ⟨exec,checked,rfl⟩
    exact ⟨_,_,run_iff.mpr ⟨exec,rfl⟩,then_iff.mpr ⟨_,checks_iff.mpr checked,
      done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def Success (p : ParameterScope.Program) : Prop :=
  p.valid = true ∧ ∃ report, Trace (evaluate p) {} report report.final

theorem success_iff : Success p ↔ p.Success := by
  apply and_congr Iff.rfl
  apply exists_congr; intro report
  rw [evaluate_iff,and_iff_left rfl]

theorem check_iff : p.check = true ↔ Success p := by
  refine ⟨fun checked => success_iff.mpr (ParameterScope.Program.success checked),?_⟩
  rintro ⟨valid,out,run⟩
  obtain ⟨executed,checked,_⟩ := evaluate_iff.mp run
  have tests := (verify_iff.mp (checks_iff.mpr checked)).1
  rw [ParameterScope.Program.check,Bool.and_eq_true,executed_iff.mpr executed]
  exact ⟨valid,tests⟩

theorem unique {x y : Report} {s t : Store}
    (first : Trace (evaluate p) {} x s) (second : Trace (evaluate p) {} y t) :
    x = y ∧ s = t :=
  AnnexEvalComposition.unique first second

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict src} : Pass strict src ↔ ParameterScope.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,success_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,success_iff.mpr run⟩

theorem pass {src header body : String} {ts : ParameterScope.Tokens} {p : ParameterScope.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ p.check = true := by
  obtain ⟨ts,p,bound,parsed,ran⟩ := ok
  exact ⟨ts,p,bound,parsed,check_iff.mpr ran⟩

end JsProof.Test262.ParameterScopeComposition
