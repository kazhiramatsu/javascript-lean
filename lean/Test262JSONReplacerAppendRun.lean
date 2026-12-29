import Test262JSONReplacerAppendCall

/-! Install the toJSON closure on the input object first, then create
the replacer. Equality is checked on the writer's complete output. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerAppend
open Objects
open Values (Text checked_all)
open JSONInterceptor (run ran Ran)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Row where
  input : JSONStringValue.Term
  key : Option String
  suffix : Text
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def target (q : Row) : JSONCallback.Expr :=
  .record [(JSONWrite.field,.fn (.give q.input))]

def evaluate (q : Row) : Option Unit := do
  let (v,w) ← JSONCallback.evaluate JSONCallback.initial (target q)
  let (fn,t) := JSONInterceptor.install w
  let (.normal (some xs),_) ← run fn (body q.key q.suffix) t v | none
  guard (decide (xs = q.expected))

def good (q : Row) := (evaluate q).isSome

def Holds (q : Row) : Prop :=
  ∃ v w fn t u,
    JSONCallback.evaluate JSONCallback.initial (target q) = some (v,w) ∧
    JSONInterceptor.install w = (fn,t) ∧
    Ran fn (body q.key q.suffix) t v (.normal (some q.expected),u)

theorem holds {q} (ok : good q = true) : Holds q := by
  unfold good at ok
  cases worked : evaluate q with
  | none => rw [worked] at ok;cases ok
  | some _ =>
    unfold evaluate at worked
    obtain ⟨⟨v,w⟩,built,worked⟩ := bind_some_iff.mp worked
    obtain ⟨⟨response,u⟩,done,worked⟩ := bind_some_iff.mp worked
    cases response with
    | normal result =>
      cases result with
      | some xs =>
        rw [of_decide_eq_true (acceptedGuard worked)] at done
        exact ⟨v,w,_,_,u,built,rfl,ran done⟩
      | none => cases worked
    | _ => cases worked

def check (p : Program) := p.all good
def Verified (p : Program) := ∀ q ∈ p, Holds q

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ mem => holds ((checked_all good p).mp ok _ mem)

end JsProof.Test262.JSONReplacerAppend
