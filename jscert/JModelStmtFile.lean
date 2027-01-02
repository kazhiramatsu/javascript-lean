import JModelStmtProgram
import JModelBoundProgram

/-!
Both Script modes start on a fresh realm. A directive contributes
its own string value if the remaining statements complete empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairRun
open Test262 Test262.StatementPair
open GeneratorMeta (V num key str unpack repack)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPair.Program}
  {place : Place} {head : StatementPair.Head} {tail : StatementPair.Last}
  {slot value : Option V} {strict : Bool} {src input : String}

def Certificate (strict : Bool) (input : String) (p : StatementPair.Program) :=
  ReadProgram.Total StatementPair.lex StatementPair.parse (program (.script strict)) input p
    (fun h => h = StatementPair.start)
    (fun h v t => StatementPair.Ran (.script strict) p h v t ∧
      (v = none ↔ p.last = .block ∧ p.first.slot = none ∧ strict = false))

def Source (caller : Bool) (src : String) :=
  ∃ h input p, src = script caller (h ++ input) ∧ headerOK h = true ∧
    ∀ strict, Certificate strict input p

theorem file : StatementPair.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,p,⟨h,input,same,valid,tokens⟩,parsed,all⟩
    refine ⟨h,input,p,same,valid,fun caller => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    obtain ⟨v,t,ok⟩ := all caller
    refine ⟨v,t,(ReadProgram.actual_of_parse tokens parsed).mpr (trace_iff.mpr ok),ok,?_⟩
    rw [ok.empty_iff]
    cases caller <;> simp only [Place.seed,reduceCtorEq]
  · rintro ⟨h,input,p,same,valid,both⟩
    obtain ⟨ts,tokens,parsed⟩ := (both strict).parsed
    refine ⟨ts,p,⟨h,input,same,valid,tokens⟩,parsed,?_⟩
    intro caller
    obtain ⟨v,t,_,ok,_⟩ := (both caller).all _ rfl
    exact ⟨v,t,ok⟩

theorem strict_empty {a : StatementPair.Head} (empty : a.slot = none)
    (ok : Certificate true input ⟨a,.block⟩) :
    ∃ t, ReadProgram.Trace (program (.script true) ⟨a,.block⟩)
      StatementPair.start (some (str "use strict")) t := by
  obtain ⟨v,t,_,ran,_⟩ := ok.all _ rfl
  have keep := ran.keep
  rw [Place.prior,empty] at keep
  cases keep
  exact ⟨t,trace_iff.mpr ran⟩

end JsProof.JSCert.Registered.PairRun
