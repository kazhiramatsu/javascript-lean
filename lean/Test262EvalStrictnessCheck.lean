import Test262EvalStrictnessCases

/-!
The small decision procedure checks the full parsed action, strictness and expected operands. It is equivalent to the actual evaluation, inherited error observation and ordered counter checks in every requested mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

inductive Scenario where
  | scopeProbe (direct : Bool) (text : Text)
  | strictProbe (text : Text)
  | sequence (x y z : Increment)
  deriving Lean.ToExpr

structure Program where
  mode : Mode
  test : Scenario
  deriving Lean.ToExpr

def Increment.ok (x : Increment) (k : Before) (n : Nat) :=
  decide (readBody x.text = some ⟨false,.count k⟩) && decide (x.expected = n)

theorem Increment.ok_iff {x : Increment} {k n} :
    x.ok k n = true ↔ x.hits k n := by
  rw [Increment.ok,Increment.hits,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

def works (caller : Bool) : Scenario → Bool
  | .scopeProbe direct text =>
    match readBody text with
    | some ⟨flag,.declare _⟩ => (Site.mk caller direct).strict flag
    | _ => false
  | .strictProbe text => decide (readBody text = some ⟨true,.assign⟩)
  | .sequence x y z => (x.ok .reserved 1 && y.ok .objectEnv 2) && z.ok .missing 3

def Observed (caller : Bool) : Scenario → Prop
  | .scopeProbe direct text =>
    ∃ flag position, readBody text = some ⟨flag,.declare position⟩ ∧
      BlockRun ⟨caller,direct⟩ text position flag
  | .strictProbe text => readBody text = some ⟨true,.assign⟩ ∧ StrictWrite caller text
  | .sequence x y z =>
    x.hits .reserved 1 ∧ y.hits .objectEnv 2 ∧ z.hits .missing 3 ∧ CountRun caller x y z

theorem works_iff (caller : Bool) (p : Scenario) : works caller p = true ↔ Observed caller p := by
  cases p with
  | scopeProbe direct text =>
    rw [works,Observed]
    constructor
    · intro ok
      cases h : readBody text with
      | none => rw [h] at ok; cases ok
      | some u =>
        obtain ⟨flag,code⟩ := u
        rw [h] at ok
        cases code with
        | declare pos => exact ⟨flag,pos,rfl,scope h ok⟩
        | assign | count => cases ok
    · rintro ⟨flag,pos,h,valid⟩
      rw [h]
      exact valid.strictCode
  | strictProbe text =>
    rw [works,Observed,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,strictWrite h caller⟩,fun h => h.1⟩
  | sequence x y z =>
    rw [works,Observed,Bool.and_eq_true,Bool.and_eq_true,Increment.ok_iff,Increment.ok_iff,
      Increment.ok_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c,ordered a b c caller⟩,fun ⟨a,b,c,_⟩ => ⟨⟨a,b⟩,c⟩⟩

def check (p : Program) :=
  match p.mode with
  | .both => works false p.test && works true p.test
  | .sloppy => works false p.test
  | .strict => works true p.test

theorem check_iff (p : Program) :
    check p = true ↔ ∀ strict, p.mode.includes strict = true → Observed strict p.test := by
  obtain ⟨mode,test⟩ := p
  cases mode with
  | both =>
    change (works false test && works true test) = true ↔ ∀ b, true = true → Observed b test
    rw [Bool.and_eq_true,works_iff,works_iff]
    exact ⟨fun ⟨a,b⟩ strict _ => by cases strict; exact a; exact b,
      fun h => ⟨h false rfl,h true rfl⟩⟩
  | strict =>
    change works true test = true ↔ ∀ b, b = true → Observed b test
    rw [works_iff]
    exact ⟨fun h _ mode => by cases mode; exact h,fun h => h true rfl⟩
  | sloppy =>
    change works false test = true ↔ ∀ b, (!b) = true → Observed b test
    rw [works_iff]
    exact ⟨fun h b mode => (by cases b; exact h; cases mode),fun h => h false rfl⟩

end JsProof.Test262.EvalStrictness
