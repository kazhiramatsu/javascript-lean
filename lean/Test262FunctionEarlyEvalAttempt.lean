import Test262FunctionEarlyEvalRead

/-! A failed read is unsupported. The early-error path must explain
why a fully recognized head fails. No declaration instantiation or
evaluation of the nested body occurs after that rejection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

def attempt (strict : Bool) (s : Text) :=
  match read s with
  | none => false
  | some h => !h.valid strict

structure SyntaxError (strict : Bool) (s : Text) : Prop where
  rejected : ∃ ts h, Inside s ts ∧ recognize ts = some h ∧ Rejection strict h
  excludesValid : ∀ h, read s = some h → ¬ h.Legal strict

theorem syntax_error (ok : attempt strict s = true) : SyntaxError strict s := by
  unfold attempt at ok
  cases readHead : read s with
  | none => rw [readHead] at ok;cases ok
  | some h =>
    rw [readHead] at ok
    change (!h.valid strict) = true at ok
    rw [Bool.not_eq_true'] at ok
    have bad := (rejects_iff h).mp ok
    obtain ⟨ts,scanned,parsed⟩ := analyzed readHead
    refine ⟨⟨ts,h,scanned,parsed,bad⟩,?_⟩
    intro j another
    cases readHead.symm.trans another
    exact excludes bad

inductive Calls (strict : Bool) : List Text → Nat → Prop where
  | done : Calls strict [] 0
  | next : SyntaxError strict s → Calls strict ss n → Calls strict (s::ss) (n+1)

theorem calls {ss : List Text} (ok : ss.all (attempt strict) = true) : Calls strict ss ss.length := by
  induction ss with
  | nil => exact .done
  | cons s ss ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (syntax_error first) (ih rest)

theorem Calls.each (ok : Calls strict ss n) : ∀ s ∈ ss, SyntaxError strict s := by
  induction ok with
  | done => intro _ h;cases h
  | next first _ ih =>
    intro s mem
    cases mem with
    | head => exact first
    | tail _ rest => exact ih s rest

end JsProof.Test262.FunctionEarlyEval
