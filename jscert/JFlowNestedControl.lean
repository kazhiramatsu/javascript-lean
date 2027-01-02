import JFlowLexical

/-!
Inside a block, only a normally completing arm passes a sequence
of changes to the next statement. Return values and failures cross
the block boundary directly.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.NestedControl
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings Pieces
variable {m : Module} {keys : List String} {rights : Rights} {a b : Stmt} {e : Flow.Expr}

def reuse (proof : Piece m keys rights a)
    (same : ∀ {cs s f out t}, Scope m s keys f rights →
      (Runs (guarded m cs) (exec m b) s out t ↔ Runs (guarded m cs) (exec m a) s out t)) :
    Piece m keys rights b where
  compute := proof.compute
  needs := proof.needs
  covered := proof.covered
  runs := by
    intro cs s f gate frame
    obtain ⟨u,ran,apart⟩ := proof.runs gate frame
    exact ⟨u,(same frame).mpr ran,apart⟩
  required := by
    intro cs s f out t frame run
    exact proof.required frame ((same frame).mp run)

def skip : Piece m keys rights .skip where
  compute _ := .ok []
  needs _ _ _ := True
  covered := by intro _ _ _ _; trivial
  runs := by
    intro cs s f gate frame
    refine ⟨s,?_,rfl,rfl,Journal.Valid.nil,rfl⟩
    rw [exec]
    exact .done
  required := by intro _ _ _ _ _ _ _; trivial

def returned (arg : Calculation m keys e) : Piece m keys rights (.ret e) where
  compute f := .error (arg.compute f)
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate frame
    have run := arg.runs gate frame.base
    refine ⟨s,?_,rfl,rfl,trivial⟩
    rw [exec]
    cases val : arg.compute f with
    | ok x =>
      rw [val] at run
      exact run.thenDo .done
    | error err =>
      rw [val] at run
      exact Application.stop run
  required := by
    intro cs s f out t frame run
    rw [exec] at run
    obtain ⟨_,_,head⟩ := Application.prefix_run run
    exact arg.required frame.base head

def pick (test : Comma.Result) (yes no : Outcome) : Outcome :=
  match test with
  | .error err => .error (.error err)
  | .ok v => if Flow.truth v then yes else no

theorem branch_iff {sys : Machine} {s t : World} {v : Val} {out : Flow.Exit Unit}
    (head : Runs sys (eval m e) s (.ok v) s) :
    Runs sys (exec m (.branch e a b)) s out t ↔
      Runs sys (if Flow.truth v then exec m a else exec m b) s out t := by
  rw [exec,Application.next_iff head]

def branch (test : Condition.Test m keys e) (yes : Piece m keys rights a)
    (no : Piece m keys rights b) : Piece m keys rights (.branch e a b) where
  compute f := pick (test.compute f) (yes.compute f) (no.compute f)
  needs cs h f := test.needs cs h f ∧ after (test.compute f)
    (fun v => if Flow.truth v then yes.needs cs h f else no.needs cs h f)
  covered := by
    intro cs gate h f
    refine ⟨test.covered gate _ _,after_iff.mpr ?_⟩
    intro v _
    split
    · exact yes.covered gate _ _
    · exact no.covered gate _ _
  runs := by
    intro cs s f gate frame
    have head := test.runs gate.1 frame.base
    cases hit : test.compute f with
    | error err =>
      rw [hit] at head
      refine ⟨s,?_,rfl,rfl,trivial⟩
      rw [exec]
      exact Application.stop head
    | ok v =>
      rw [hit] at head
      have need := after_iff.mp gate.2 v hit
      rw [pick]
      cases value : Flow.truth v <;> rw [value] at need
      · obtain ⟨t,ran,apart⟩ := no.runs need frame
        refine ⟨t,?_,apart⟩
        rw [branch_iff head,value]
        exact ran
      · obtain ⟨t,ran,apart⟩ := yes.runs need frame
        refine ⟨t,?_,apart⟩
        rw [branch_iff head,value]
        exact ran
  required := by
    intro cs s f out t frame run
    rw [exec] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := test.required frame.base first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v hit
    have head := test.runs gate frame.base
    rw [hit] at head
    rw [Application.next_iff head] at run
    cases eq : Flow.truth v <;> rw [eq] at run
    · exact no.required frame run
    · exact yes.required frame run

end JsProof.JSCert.FlowBridge.NestedControl
