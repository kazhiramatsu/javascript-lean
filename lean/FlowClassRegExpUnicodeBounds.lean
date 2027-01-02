import FlowClassRegExpUnicodeLoopFile

/-! The finite Boolean scan has an extra bound check. Separate it
    from execution until the loop reader has established these bounds. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

open RegExpUnicodeError (Step checkOne)
open RegExpUnicodeError.ErrorFlow (attempt attempt_iff raised calls)
open RegExpInvalid.ErrorFlow (recognized)

def scope : Program → Prop
  | [] => True
  | .direct _ :: xs => scope xs
  | .loop b :: xs => (b.low ≤ b.high ∧ b.high < 128) ∧ scope xs

theorem checked {x} (known : Extends h) (one : Step h x) : checkOne x = true := by
  have ran := Flow.Linear.runs_iff.mp ((attempt_iff known).mpr ⟨one,rfl,rfl⟩)
  have names := RegExpUnicodeError.names known
  rw [attempt,sequence,RegExpMatch.AccessFlow.path_effect,
    ite_eq_left (RegExpMatch.AccessFlow.resolves.mpr (.cons names.1 (.cons names.2 .nil)))] at ran
  change effect (RegExpInvalid.ErrorFlow.call Objects.RegExpStrict.invalid x) h = _ at ran
  rw [calls (RegExpUnicodeError.proto known)] at ran
  change recognized Objects.RegExpStrict.invalid x = true
  cases eq : recognized Objects.RegExpStrict.invalid x
  · rw [eq] at ran; cases ran
  rfl

theorem scan_all {n b} (known : Extends h) (ran : Iterates b h n t) :
    ∃ k, n+k = b.high+1 ∧ b.scan n k = true := by
  induction ran with
  | stop last _ => exact ⟨0,last,rfl⟩
  | skip _ no _ ih =>
    obtain ⟨k,eq,tail⟩ := ih known
    rw [Nat.succ_add] at eq
    refine ⟨k+1,eq,?_⟩
    rw [Body.scan,enter_eq no]; exact tail
  | check _ yes step _ ih =>
    obtain ⟨k,eq,tail⟩ := ih (preserved known)
    rw [Nat.succ_add] at eq
    refine ⟨k+1,eq,?_⟩
    rw [Body.scan,enter_eq yes,checked known step]; exact tail

theorem all_scoped {p} (known : Extends h) (ran : Ran h p t) (valid : scope p) :
    check p = true := by
  induction ran with
  | nil => rfl
  | direct one _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨checked known one,ih (preserved known) valid⟩
  | loop body _ ih =>
    obtain ⟨k,eq,tail⟩ := scan_all known body
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true valid.1,?_⟩,ih (more known body) valid.2⟩
    rw [← eq,Nat.add_sub_cancel_left]
    exact tail

theorem complete_check {p} (valid : scope p) : Complete p ↔ check p = true :=
  ⟨fun ⟨_,run⟩ => all_scoped start ((trace_iff start).mp run) valid,
    fun ok => complete_iff.mpr (verified ok)⟩

theorem empty_loop :
    ∃ p, Complete p ∧ ¬ scope p ∧ check p = false := by
  let b : Body := ⟨1,0,[],[],[]⟩
  exact ⟨[.loop b],complete_iff.mpr ⟨RegExpEscape.installed,_,
    .loop (.stop rfl (by
      rw [Number.natural_le (by decide) (by decide)]
      rfl)) .nil,start⟩,fun no => Nat.not_succ_le_zero _ no.1.1,rfl⟩

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
