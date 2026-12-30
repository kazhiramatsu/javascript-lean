import Test262StringCodeAliasDelete

/-! Both direct Call and EvaluateNew receive the saved value. New
evaluates all argument expressions before the missing [[Construct]]
check and never runs ToNumber on the method arguments. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodeAlias
open Objects
open StringCodes (Method)
open Values (Text)
open StringScripts (World)
open StringCalls (Input)

inductive Program where
  | metadata (m : Method) (tag : Text) (arity : Nat)
  | call (m : Method) (alias : String) (args : List Input) (expect : Text)
  | construct (m : Method) (alias : String) (args : List Input) (handler : MethodFacts.Handler)
  deriving Repr, Lean.ToExpr

inductive EvaluatedNew (m : Method) (alias : String) (args : List Input) :
    Objects.Completion Unit → World → Prop where
  | rejects (captured : Saved m alias)
      (ready : StringCalls.Arguments args (after m alias) vs t)
      (absent : ¬ Constructors.Constructible (methodValue m)) :
      EvaluatedNew m alias args .typeError t

def check : Program → Bool
  | .metadata _ tag n => decide (tag = Assignments.ascii "function" ∧ n = 1)
  | .call m alias args want =>
    match StringCodes.dispatch (after m alias) ⟨m,args⟩ with
    | some (.text s,_) => decide (s = want)
    | _ => false
  | .construct m alias args handler =>
    match StringCalls.args args (after m alias) with
    | some _ => !Constructors.isConstructor (methodValue m) && handler.check
    | _ => false

inductive Verified : Program → Prop where
  | traits : Metadata m tag n → Verified (.metadata m tag n)
  | called : Saved m alias → StringCodes.Dispatched (after m alias) ⟨m,args⟩ (.text want,t) →
      Verified (.call m alias args want)
  | caught : EvaluatedNew m alias args .typeError t → MethodFacts.Handler.Passed handler →
      Verified (.construct m alias args handler)

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | metadata m tag n =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    exact .traits (metadata m)
  | call m alias args want =>
    rw [check] at ok
    split at ok
    next s t run =>
      cases of_decide_eq_true ok
      exact .called (saved_value m alias) (StringCodes.dispatched run)
    next => cases ok
  | construct m alias args handler =>
    rw [check] at ok
    split at ok
    next pair done =>
      obtain ⟨vs,t⟩ := pair
      have seen := MethodFacts.caught ((Bool.and_eq_true ..).mp ok).2
      exact .caught (.rejects (saved_value m alias) (StringCalls.evaluated done)
        (Constructors.method_not_constructor _)) seen
    next => cases ok

end JsProof.Test262.StringCodeAlias
