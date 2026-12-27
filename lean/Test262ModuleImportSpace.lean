import Test262ModuleImportSpaceResult

/-!
Positive and negative observations of the same linked namespace.
Check both Script variants separately. A failed expectation reaches
the harness as an assertion failure. Unsupported syntax, failed links
or an unobserved callback cannot supply negative evidence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open Objects

def probe (g : Goal) (files : List Modules.File) : Option Bool := do
  let r ← Read.graph g files
  let e ← evaluate r
  return e.passed

def check (g : Goal) (files : List Modules.File) : Bool :=
  probe g files == some true

def Pass (g : Goal) (files : List Modules.File) : Prop :=
  ∃ r s, Reads g files r ∧ Executes r s ∧ s.passed = true ∧
    s.report.notice = ModuleDynamic.returned ∧ s.report.state.unhandled = [] ∧
    ∃ start, Checked r start r.program.body s.after

theorem evidence {g files b} (ok : probe g files = some b) :
    ∃ r s, Reads g files r ∧ Executes r s ∧ s.passed = b ∧ s.report.notice = result b := by
  unfold probe at ok
  obtain ⟨r,seen,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,done_,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨r,s,parsed seen,executed done_,rfl,(executed done_).finalState.notified⟩

theorem sound {g files} (ok : check g files = true) : Pass g files := by
  obtain ⟨r,s,parsed_,ran,h,notice⟩ := evidence (g := g) (files := files) (b := true)
    (eq_of_beq ok)
  obtain ⟨_,_,t,_,_,_,last⟩ := ran.continuation
  rw [h] at last
  exact ⟨r,s,parsed_,ran,h,notice,ran.finalState.quiet,t,checked last⟩

theorem failed_probe {g files} (ok : probe g files = some false) :
    ∃ r s, Reads g files r ∧ Executes r s ∧ s.passed = false ∧
      s.report.notice = ModuleDynamic.assertionFailed := evidence ok

-- Strictness belongs to the caller. Both evaluations are required
-- even when only the checked expression's internal mode differs.
def bothModes (files : List Modules.File) : Bool :=
  check (.script false) files && check (.script true) files

theorem both {files} (h : bothModes files = true) :
    ∀ b, Pass (.script b) files := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  intro strictMode
  cases strictMode
  · exact sound a
  · exact sound b

-- The differential observer must see every check, including iterations.
-- The count is an untrusted proposal checked alongside both source goals.
def counted (g : Goal) (files : List Modules.File) (n : Nat) : Bool :=
  match Read.graph g files >>= evaluate with
  | none => false
  | some e => e.passed && decide (e.after.checks = n)

def Observes (g : Goal) (files : List Modules.File) (n : Nat) : Prop :=
  Pass g files ∧ ∃ r s, Reads g files r ∧ Executes r s ∧ s.passed = true ∧ s.after.checks = n

theorem counted_sound {g files n} (h : counted g files n = true) : Observes g files n := by
  unfold counted at h
  cases value : Read.graph g files >>= evaluate with
  | none => rw [value] at h; cases h
  | some s =>
    rw [value] at h
    obtain ⟨r,seen,ran⟩ := Assign.bind_some_iff.mp value
    obtain ⟨passed,count⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨sound ?_,r,s,parsed seen,executed ran,passed,of_decide_eq_true count⟩
    have ok : probe g files = some true :=
      Assign.bind_some_iff.mpr ⟨r,seen,Assign.bind_some_iff.mpr ⟨s,ran,congrArg some passed⟩⟩
    rw [check,ok]
    rfl

theorem counted_both {files n}
    (ok : (counted (.script false) files n && counted (.script true) files n) = true) :
    ∀ b, Observes (.script b) files n := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  intro mode
  cases mode
  · exact counted_sound a
  · exact counted_sound b

end JsProof.Test262.ModuleImportSpace
