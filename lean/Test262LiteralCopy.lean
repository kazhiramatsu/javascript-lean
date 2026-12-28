import Test262LiteralCopyReader
import Test262LiteralCopyRun

/-!
Full source proofs use separate harness gates for compareArray alone and compareArray followed by three verifyProperty calls. A successful verifyProperty returns true, while the comparison alone returns undefined. Both ordinary and strict Script evaluations have the same final non-empty result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Objects
open GeneratorMeta (V key num str flag ascii unpack repack)
open Values (Text)
def probes : Form → Nat
  | .restEnumerable | .spreadEnumerable => 5
  | _ => 1

def completion (form : Form) : V :=
  if property form then flag true else .undef

def check (withProperty : Bool) (p : Program) :=
  decide (property p.form = withProperty) && (run p).isSome

def Effects (withProperty : Bool) (p : Program) (r : Result) : Prop :=
  property p.form = withProperty ∧ Execution p r

theorem check_iff {enabled p} : check enabled p = true ↔ ∃ r, Effects enabled p r := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨matched,yes⟩
    cases result : run p with
    | none => rw [result] at yes; cases yes
    | some r => exact ⟨r,matched,run_iff.mp result⟩
  · rintro ⟨r,matched,ran⟩
    exact ⟨matched,by rw [run_iff.mpr ran]; rfl⟩

def Pass (enabled strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧ Effects enabled p r

theorem pass_both {raw header body : String} {ts p enabled}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check enabled p = true) (strict : Bool) : Pass enabled strict (script strict raw) := by
  obtain ⟨r,run⟩ := check_iff.mp ok
  exact ⟨ts,p,r,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem replay {enabled strict src} (ok : Pass enabled strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check enabled p = true := by
  obtain ⟨ts,p,r,source,parsed,run⟩ := ok
  exact ⟨ts,p,source,parsed,check_iff.mpr ⟨r,run⟩⟩

theorem successful {enabled p r} (ok : Effects enabled p r) :
    (probes p.form = if enabled then 5 else 1) ∧
    (completion p.form = if enabled then flag true else .undef) ∧
    r.final.extra.snapshots = 1 ∧ r.final.extra.own = wanted p.form ∧
    r.final.extra.gets = picks p.form ∧ Checks (text p.actual) r.trace.heap (picks p.form) r.final := by
  obtain ⟨rfl,ran⟩ := ok
  obtain ⟨snap,_,_,_,_,own,gets,all⟩ := observed ran
  refine ⟨?_,rfl,snap,own,gets,all⟩
  cases p.form <;> rfl

theorem no_reads {p r} (ok : Effects false p r) :
    r.final.extra.gets = [] ∧ reads r.trace.events = [] ∧ writes r.trace.events = [] := by
  obtain ⟨_,_,_,_,written,_,gets,_⟩ := observed ok.2
  rw [picks,ok.1] at gets
  have consistent := ok.2.2.2.2.1
  obtain ⟨_,_,seen,_,_⟩ := of_decide_eq_true consistent
  have frame := (checked_all ok.2.2.2.2.2).2
  have none : r.final.extra.gets = [] := gets
  exact ⟨none,seen.symm.trans ((congrArg Memory.gets frame).symm.trans none),written.symm.trans none⟩

theorem fresh_only {p r} (ok : Effects true p r) :
    r.final.extra.gets = expose ∧
      Checks (text p.actual) r.trace.heap expose r.final := by
  have picksEq : picks p.form = expose := by rw [picks,ok.1]; rfl
  obtain ⟨_,_,_,_,gets,checked⟩ := successful ok
  rw [picksEq] at gets checked
  exact ⟨gets,checked⟩

end JsProof.Test262.LiteralCopy
