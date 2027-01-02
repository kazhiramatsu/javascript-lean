import JSourceCallReportFormat

/-!
Use render with a rule directly, or showPolicy with a named rule.
An unknown policy is never treated as permission. The pure runner
also returns structured locations and a status code for command-line use.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReport
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition CallDiagnostic
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}
variable {f g : CallDiagnostic.Frame} {r : Issue} {chain : List Parent} {d : Detail}

def policy : String → Option Rule
  | "allow" => some (fun _ _ => true)
  | "deny" => some (fun _ _ => false)
  | "beforeReset" => some CallVisit.beforeReset
  | "withoutThird" => some CallVisit.withoutThird
  | _ => none

def choices := "Choose allow, deny, beforeReset or withoutThird."

def unknown : Output := ⟨2,"Unknown policy. " ++ choices,[]⟩

def runPolicy (source name : String) : Output :=
  match policy name with
  | none => unknown
  | some rule => report source rule

def showPolicy (source name : String) := (runPolicy source name).message

variable {name : String} {row : Row}

theorem selected (h : policy name = some accepts) :
    runPolicy source name = report source accepts := by rw [runPolicy,h]

theorem unknown_policy (h : policy name = none) :
    (runPolicy source name).code = 2 ∧ (runPolicy source name).positions = [] := by
  rw [runPolicy,h]
  exact ⟨rfl,rfl⟩

theorem success_iff :
    (runPolicy source name).code = 0 ↔ ∃ rule doc y,
      policy name = some rule ∧ Indexed source doc ∧ Permitted rule doc.tree y := by
  have e : (runPolicy source name).code = 0 ↔
      ∃ rule y, policy name = some rule ∧ diagnose source rule = .approved y := by
    unfold runPolicy
    cases policy name with
    | none => simp [unknown]
    | some rule =>
      unfold report
      cases state : diagnose source rule <;> simp [state]
  rw [e]
  constructor
  · rintro ⟨rule,y,known,run⟩
    obtain ⟨doc,ready,permit⟩ := approved_iff.mp run
    exact ⟨rule,doc,y,known,ready,permit⟩
  · rintro ⟨rule,doc,y,known,ready,permit⟩
    exact ⟨rule,y,known,approved_iff.mpr ⟨doc,ready,permit⟩⟩

theorem rejection_iff :
    (runPolicy source name).code = 1 ↔
      ∃ rule r, policy name = some rule ∧ Refusal source rule r := by
  simp only [← denied_iff]
  unfold runPolicy
  cases policy name with
  | none => simp [unknown]
  | some rule =>
    unfold report
    cases state : diagnose source rule <;> simp [state]

theorem unresolved_iff :
    (runPolicy source name).code = 2 ↔ policy name = none ∨ ¬ ∃ doc, Indexed source doc := by
  unfold runPolicy
  cases policy name with
  | none => simp [unknown]
  | some rule =>
    rw [← unsupported_iff (accepts := rule)]
    unfold report
    cases state : diagnose source rule <;> simp [state]

theorem policy_positions (hit : row ∈ (runPolicy source name).positions) :
    Exact source row ∧ ∃ rule r, policy name = some rule ∧
      Refusal source rule r ∧ row ∈ rows source r := by
  cases h : policy name with
  | none => rw [(unknown_policy h).2] at hit; cases hit
  | some rule =>
    rw [selected h] at hit
    refine ⟨output_exact hit,rule,?_⟩
    unfold report at hit
    cases e : diagnose source rule <;> rw [e] at hit
    · cases hit
    · cases hit
    · exact ⟨_,rfl,denied_iff.mp e,hit⟩

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.selected
#print axioms JsProof.JSCert.Source.CallReport.unknown_policy
#print axioms JsProof.JSCert.Source.CallReport.success_iff
#print axioms JsProof.JSCert.Source.CallReport.rejection_iff
#print axioms JsProof.JSCert.Source.CallReport.unresolved_iff
#print axioms JsProof.JSCert.Source.CallReport.policy_positions
