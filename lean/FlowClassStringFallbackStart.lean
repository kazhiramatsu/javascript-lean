import FlowClassStringFallbackReturn

/-! Bind the fresh receiver before borrowing the selected intrinsic.
    The start of a try script includes its undefined result binding. -/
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

def initialAt (mode : Bool) (p : Program) : World :=
  let boot := StringCaseChecks.CasesFlow.start mode
  match p.goal with
  | .value _ _ => boot
  | .caught result _ _ => StringCalls.remember result .undef boot

theorem start_plain (p : Program) : initialAt false p = p.start := by
  cases p with
  | mk n f d goal => cases goal <;> rfl

theorem start_locale (p : StringLocaleFallback.Program) : initialAt true (plain p) = p.start := by
  cases p with
  | mk n f d goal => cases goal <;> rfl

def prepare (mode : Bool) (p : Program) : Code Methods :=
  (source [] (.object p.fields)).bind fun x =>
  .read fun h => .write (StringCalls.remember p.name x.1 h)
    ((borrow (target mode p.direction) (.binding p.name)).bind fun _ => .done x.2)

theorem prepare_iff :
    Runs machine (prepare mode p) h ms t ↔
    ∃ v u, StringSplitOrder.Loaded h [] (.object p.fields) v u ms ∧
      StringMethodLoan.Transferred (target mode p.direction)
        (StringCalls.remember p.name v u) (.binding p.name) t := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,table⟩,u,made,last⟩
    rw [Runs.read_iff,Runs.write_iff,Runs.bind_iff] at last
    obtain ⟨_,_,moved,done⟩ := last
    cases done
    exact ⟨v,u,source_iff.mp made,borrow_iff.mp moved⟩
  rintro ⟨v,u,made,moved⟩
  exact ⟨(v,ms),u,source_iff.mpr made,.read (.write (.bind (borrow_iff.mpr moved) .done))⟩

theorem prepared_iff : Runs machine (prepare false p) (initialAt false p) ms t ↔
    Prepared p t ms := by
  rw [start_plain,prepare_iff];rfl

theorem prepared_locale {q} : Runs machine (prepare true (plain q)) (initialAt true (plain q)) ms t ↔
    StringLocaleFallback.Prepared q t ms := by
  rw [start_locale,prepare_iff];rfl

end JsProof.Test262.StringCaseFallback.FallbackFlow
