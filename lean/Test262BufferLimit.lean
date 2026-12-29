import Test262BufferLimitRead

/-!
A diagnostic establishes both the pinned-style failure checks and a modeled counterexample. It makes no unconditional passing claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferLimit
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


def small := (Capacity.limit 65536).host
def ample := (Capacity.limit Amount.largest.value).host

def check (p : Program) : Bool :=
  need small p .seven == some false && need small p .largest == some false &&
  need ample p .seven == some true

theorem checked (p : Program) : check p = true := by
  rw [check,small,ample,Capacity.threshold,Capacity.threshold,Capacity.threshold]
  rfl

def Counter (p : Program) (h : Host) :=
  Created h (p.request .seven) (.ok (fresh p .seven),reached p .seven) ∧
    ¬ ∃ out, BufferBuild.Checked h p.tests out

theorem counter {p h} (allowed : need h p .seven = some true) :
    Counter p h := by
  refine ⟨(success_iff ..).mpr allowed,?_⟩
  rintro ⟨o,ok⟩
  have denied := ((pass_iff ..).mp ok).1.1
  rw [allowed] at denied
  cases denied

structure Contrast (p : Program) : Prop where
  arithmetic : ∀ m : Amount, m.evaluate = some (.ofNat m.value) ∧
    DataViews.toIndex (.ofNat m.value) = .ok m.value
  limited : BufferBuild.Checked small p.tests (Output p)
  admitted : Counter p ample
  conditional : ∀ h out, BufferBuild.Checked h p.tests out ↔ Necessary p h ∧ out = Output p
  cutoff : ∀ n, BufferBuild.Checked (Capacity.limit n).host p.tests (Output p) ↔
    n < Amount.seven.value

theorem contrast (p : Program) (approved : check p = true) : Contrast p := by
  obtain ⟨pair,allowed⟩ := Bool.and_eq_true _ _ |>.mp approved
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp pair
  exact ⟨fun x => ⟨x.exact,x.index⟩,
    (pass_iff ..).mpr ⟨⟨eq_of_beq a,eq_of_beq b⟩,rfl⟩,counter (eq_of_beq allowed),
    fun h o => pass_iff h p o,fun n => Capacity.caught_iff n p⟩

def Diagnostic (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Contrast p

theorem diagnostic {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,contrast p ok⟩

theorem Diagnostic.replay {mode src} (ok : Diagnostic mode src) :
    ∃ ts p, LexedWith lex mode src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,_⟩ := ok
  exact ⟨ts,p,tokens,parsed,checked p⟩

theorem Diagnostic.not_portable {mode src} (ok : Diagnostic mode src) :
    ∃ ts p, LexedWith lex mode src ts ∧ parse ts = some p ∧
      BufferBuild.Checked small p.tests (Output p) ∧ Counter p ample := by
  obtain ⟨ts,p,tokens,parsed,both⟩ := ok
  exact ⟨ts,p,tokens,parsed,both.limited,both.admitted⟩

end JsProof.Test262.BufferLimit
