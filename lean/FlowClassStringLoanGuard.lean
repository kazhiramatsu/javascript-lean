import FlowClassStringScopeCall
import Test262StringLoanChecks

/-! The intrinsic and its installed conversion methods persist across
    the chain of strict inequalities. If the comparison fails, the
    remaining calls in the disjunction are not evaluated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLoan.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringCoercion (Call Frame)
open StringCoercion.ScopeFlow (heap)
open StringMethodLoan (Site)
open StringSplitOrder (Methods)
open Values (Datum)

abbrev Step := Methods → Call → Flow.Linear.Code World Datum

def Models (step : Step) (post : Post) :=
  ∀ {h ms c d t}, Runs machine (step ms c) h d t ↔ post ⟨h,ms⟩ c d t

variable {step : Step} {post : Post}

def compare (step : Step) (ms : Methods) (g : Guard) : Flow.Linear.Code World Unit :=
  (step ms g.call).bind fun d => expectTrue (Harness.strict d g.expected)

abbrev chain (step : Step) (ms : Methods) := Flow.Series.compile (compare step ms)

theorem compare_iff (ok : Models step post) {ms g h t} :
    Runs machine (compare step ms g) h () t ↔
      ∃ d, post ⟨h,ms⟩ g.call d t ∧ Harness.strict d g.expected = true := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨d,u,call,test⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp test
    exact ⟨d,ok.mp call,eq⟩
  rintro ⟨d,call,eq⟩
  exact ⟨d,t,ok.mpr call,(Confirms.test ..).run.mpr ⟨eq,rfl⟩⟩

theorem skipped_iff (ok : Models step post) {ms gs h t} :
    Runs machine (chain step ms gs) h () t ↔ Skipped post ⟨h,ms⟩ gs t := by
  induction gs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro done; cases done; exact .done
  | cons g gs ih =>
    rw [chain,Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      obtain ⟨d,call,eq⟩ := (compare_iff ok).mp first
      exact .step call eq (ih.mp rest)
    intro skipped
    cases skipped with
    | step first eq rest =>
      exact ⟨_,(compare_iff ok).mpr ⟨_,first,eq⟩,ih.mpr rest⟩

theorem short_circuit {ms g h d t}
    (call : Runs machine (step ms g.call) h d t) (diff : Harness.strict d g.expected = false)
    (rest : List Guard) (last : World) : ¬ Runs machine (chain step ms (g :: rest)) h () last := by
  rintro all
  obtain ⟨_,first,_⟩ := Flow.Series.cons.mp all
  obtain ⟨_,_,other,test⟩ := Runs.bind_iff.mp first
  have agree := Flow.Linear.runs_iff.mp other
  rw [Flow.Linear.runs_iff.mp call] at agree
  cases agree
  have yes := ((Confirms.test ..).run.mp test).1
  rw [diff] at yes
  cases yes

end JsProof.Test262.StringLoan.GuardFlow
