import FlowClassRegExpCharacterWalk
import FlowLinearIsolate
import FlowClassConfirm

/-! Both true and false answers are determined by the match judgment.
    A probe borrows its input cursor without mutating the surrounding heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EscapeMatcher
open Objects EscapedClasses
open RegExpFold (Alphabet)
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Code effect sequence)
open JsProof.RegExp.Property.FlowMatch (peek peek_eq)

open Linear (runs_iff isolate isolate_iff Confirms expectTrue)

theorem true_iff_equal {a b : Bool} : (a = true ↔ b = true) ↔ a = b := by
  constructor
  · intro same
    cases a <;> cases b
    · rfl
    · exact same.mpr rfl
    · exact (same.mp rfl).symm
    · rfl
  rintro rfl
  exact Iff.rfl

theorem probe_iff {m e mode s b} :
    (∃ r, Runs machine (probe m e mode) s b r) ↔
      (Matched m e mode s ↔ b = true) := by
  obtain ⟨a,t,ran,spec⟩ := answered m e mode s
  constructor
  · rintro ⟨r,seen⟩
    have pair := Option.some.inj ((runs_iff.mp seen).symm.trans (runs_iff.mp ran))
    cases pair
    exact spec
  intro matchEq
  have same := true_iff_equal.mp (spec.symm.trans matchEq)
  cases same
  exact ⟨_,ran⟩

def expect (m : Alphabet) (e : Escape) (mode : Bool) (s : Text) (answer : Bool) :
    Code W Unit :=
  (isolate s (probe m e mode)).bind fun result =>
    expectTrue (decide (result.1 = answer))

theorem expect_iff {m e mode s b} {h t : W} :
    Runs machine (expect m e mode s b) h () t ↔
      (Matched m e mode s ↔ b = true) ∧ t = h := by
  rw [expect,Runs.bind_iff]
  constructor
  · rintro ⟨⟨a,r⟩,u,inside,last⟩
    obtain ⟨eq,same⟩ := (Confirms.test ..).run.mp last
    obtain ⟨call,reset⟩ := isolate_iff.mp inside
    cases of_decide_eq_true eq
    exact ⟨probe_iff.mp ⟨r,call⟩,same.trans reset.symm⟩
  rintro ⟨ok,rfl⟩
  obtain ⟨r,call⟩ := probe_iff.mpr ok
  exact ⟨(b,r),_,isolate_iff.mpr ⟨call,rfl⟩,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

end JsProof.Flow.EscapeMatcher
