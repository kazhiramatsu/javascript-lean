import FlowClassStringFallbackConvert

/-! All locale engines see the same receiver conversion failure,
    including engines for which no normal output was postulated. -/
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

open StringCaseChecks.CasesFlow (thrownValue)

theorem abrupt {d v s} (ok : StringCaseChecks.Thrown (ops ms) h v s t) (mode) :
    LocaleCase.run (domain mode) d (ops ms) h v =
      some (.error (.thrown (thrownValue s)),t) :=
  LocaleCase.failure_iff.mpr (Entrance.stopped_iff.mpr (.thrown ok.1 ok.2))

theorem threw_iff :
    Runs machine (invocation false p ms) h (.error (.thrown (thrownValue s))) t ↔
    Threw p ms h s t := by
  rw [invocation_iff]
  constructor
  · rintro ⟨i,u,out,entered,path,eq,failed⟩
    exact ⟨i,u,out,entered,path,eq,StringCaseChecks.thrown (d:=p.direction) failed⟩
  rintro ⟨i,u,out,entered,path,eq,failed⟩
  exact ⟨i,u,out,entered,path,eq,abrupt failed false⟩

theorem locale_threw {q} :
    Runs machine (invocation true (plain q) ms) h (.error (.thrown (thrownValue s))) t ↔
    StringLocaleFallback.Threw q ms h s t := by
  rw [invocation_iff]
  constructor
  · rintro ⟨i,u,out,entered,path,eq,failed⟩
    exact ⟨i,u,out,entered,path,eq,StringLocaleFields.thrown (d:=q.direction) failed,
      LocaleCase.failure failed⟩
  rintro ⟨i,u,out,entered,path,eq,failed,_⟩
  exact ⟨i,u,out,entered,path,eq,abrupt failed true⟩

def normal (mode : Bool) (p : Program) (ms : Methods) : Code Text :=
  (invocation mode p ms).bind fun
    | .ok x => .done x
    | _ => .blocked "expected normal return"

theorem normal_iff :
    Runs machine (normal mode p ms) h s t ↔ Runs machine (invocation mode p ms) h (.ok s) t := by
  rw [normal,Runs.bind_iff]
  constructor
  · rintro ⟨(_|_),_,head,last⟩ <;> cases last
    exact head
  exact fun ran => ⟨_,_,ran,.done⟩

end JsProof.Test262.StringCaseFallback.FallbackFlow
