import JTryReview
import JExecutionIntro
import Test262ThrowValueLaws

/-! Two independent accounts of the same observable exception. The proof
for a statement composes its actual nested expression and statement rules.
The Test262 law also applies to changes of state inside a finalizer. -/
namespace JsProof.JSCert.Typed.Execution
open Concrete ReferenceTry
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem throwLiteral (cfg : Input) (s : State) (c : Context) (b : Bool) :
    Derives cfg (.stat s c (statement b) (out s b)) := by
  let l := boolLiteral b
  let v := value b
  let e := F.expr_literal_1 l
  let reply := F.ret_2 s v
  have ev := Derives.red_expr_literal (cfg := cfg) s c l v rfl
  have get := Derives.red_spec_ref_get_value_value (cfg := cfg) s c v
  have next := Derives.red_spec_expr_get_value_1 s s c v reply get
  have expr := Derives.red_spec_expr_get_value s c e (finish s v) reply ev next
  exact Derives.red_stat_throw s c e (out s b) reply expr (Derives.red_stat_throw_1 s s c v)

theorem noBypass (s : State) (ok : s.val.ok = true) :
    ¬ canPropagate (middle s) := by
  unfold canPropagate
  rw [middleForm s ok,rawOut s ok]
  exact fun reject => reject (.inl ⟨rfl,rfl⟩)

theorem mayReplace (s : State) (ok : s.val.ok = true) :
    canPropagate (last s) := by
  unfold canPropagate
  rw [lastForm s ok]
  rintro (h | h)
  · exact absurd h.1 (by decide : "stat_try_5" ≠ "stat_try_1")
  · exact absurd h.1 (by decide : "stat_try_5" ≠ "stat_for_5")

/-- Every clean store permits the overriding throw, using the very same
input statement as the two derivations in ReferenceTry.overlap. -/
theorem throwsFalse (cfg : Input) (s : State) (c : Context) (ok : s.val.ok = true) :
    Derives cfg (.stat s c ReferenceTry.program (out s false)) := by
  have h := lastExtract s ok
  apply Derives.red_stat_try s c _ _ _ _ _ (throwLiteral cfg s c true)
  apply Derives.red_stat_try_1_throw_no_catch s s c (raised true) finalizer _ typeThrow
  apply Derives.red_stat_try_4_finally s c _ _ _ _ (throwLiteral cfg s c false)
  exact Derives.red_stat_abort s c (last s) _ h.1 (mayAbort s ok false) h.2 (mayReplace s ok)

open JsProof.Test262

/-- The independently specified Test262 transition predicts the same
payload, terminal tag and post-store. -/
theorem finalizer_agrees (cfg : Input) (s : State) (c : Context) (ok : s.val.ok = true) :
    ∃ (o : Outcome) (payload : T) (finalStore : T),
      Derives cfg (.stat s c ReferenceTry.program o) ∧
      o.val = T.node "out_ter" [finalStore,result "throw" payload] ∧
      TryFlow.Execution undef (TryFlow.raise yes) none (some (TryFlow.raise no)) s.val
        (.thrown payload,finalStore) ∧
      payload = no ∧ finalStore = s.val := by
  refine ⟨out s false,no,s.val,throwsFalse cfg s c ok,rawOut s ok false,?_,rfl,rfl⟩
  exact TryFlow.abrupt_replaces (r := (.thrown yes,s.val)) (e := .thrown no)
    rfl .absent rfl rfl

end JsProof.JSCert.Typed.Execution
