import Test262JSONReplacerSwitchCall

/-! Build the reference expression before the replacer. Serialize null
with the function, then serialize the reference with no replacer.
The two complete writer executions share the evolving heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerSwitch
open Objects
open JSONCallback (World)
open JSONInterceptor (run ran Ran)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Program where
  reference : JSONStringValue.Term
  casesList : List Arm
  deriving Repr, Lean.ToExpr

def evaluate (p : Program) : Option Unit := do
  let (v,w) ← JSONCallback.evaluate JSONCallback.initial (.term p.reference)
  let (fn,t) := JSONInterceptor.install w
  let (.normal result,u) ← run fn (body p.casesList) t (.primitive .null) | none
  let (.normal other,_) ← JSONSetup.run (JSONCallback.ops u.table u.heap)
    32 0 u.heap v .undef .undef | none
  guard (decide (result = other))

def check (p : Program) := (evaluate p).isSome

def Verified (p : Program) : Prop :=
  ∃ v w fn t result u final,
    JSONCallback.evaluate JSONCallback.initial (.term p.reference) = some (v,w) ∧
    JSONInterceptor.install w = (fn,t) ∧
    Ran fn (body p.casesList) t (.primitive .null) (.normal result,u) ∧
    JSONSetup.Run (JSONCallback.ops u.table u.heap) 32 0 u.heap v .undef .undef (.normal result,final)

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases worked : evaluate p with
  | none => rw [worked] at ok;cases ok
  | some _ =>
    unfold evaluate at worked
    obtain ⟨⟨v,w⟩,built,worked⟩ := bind_some_iff.mp worked
    obtain ⟨⟨response,u⟩,first,worked⟩ := bind_some_iff.mp worked
    cases response with
    | normal result =>
      obtain ⟨⟨next,final⟩,second,worked⟩ := bind_some_iff.mp worked
      cases next with
      | normal other =>
        rw [← of_decide_eq_true (acceptedGuard worked)] at second
        exact ⟨v,w,_,_,result,u,final,built,rfl,ran first,JSONSetup.run_iff.mp second⟩
      | _ => cases worked
    | _ => cases worked

end JsProof.Test262.JSONReplacerSwitch
