import Test262PreventAbruptRealm

set_option backward.match.sparseCases false
namespace JsProof.Test262.PreventAbrupt
open Objects
open IntegrityHandler (handler trap proxy)
open Integrity (Mutation)

inductive Expected where
  | typeError | harness
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  response : Response
  action : Mutation
  expected : Expected
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  decide (p.expected = match p.response with
    | .returns _ => Expected.typeError
    | .raises => Expected.harness)

inductive Matches : Expected → Outcome Unit Objects.Value → Prop where
  | intrinsic : Matches .typeError (.typeError,initial)
  | test : initial.node i = none →
    h.node i = some (Classes.errorInstance testProto []) →
    (∀ call, Get call h i Classes.constructorKey (.object i) 2
      (.normal (.object testCtor),h)) →
    Matches .harness (.throwValue (.object i),h)

def Verified (p : Program) : Prop :=
  (hooks p.response).base.lookup initial handler .preventExtensions =
    (.normal (some trap),initial) ∧
  ∃ out, p.action.run (ops p.response) initial proxy = some out ∧ Matches p.expected out ∧
    out.2.node IntegrityHandler.target = initial.node IntegrityHandler.target

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rcases p with ⟨response,a,expected⟩
  refine ⟨(handled _).1,?_⟩
  have eq := of_decide_eq_true ok
  cases response with
  | raises =>
    change expected = Expected.harness at eq
    cases eq
    exact ⟨_,(abrupt a).2,.test error_instance.1 error_instance.2.1
      error_instance.2.2.2.1,error_instance.2.2.1⟩
  | returns b =>
    change expected = Expected.typeError at eq
    cases eq
    cases b with
    | false => exact ⟨_,(refusal a).2,.intrinsic,rfl⟩
    | true => exact ⟨_,(invalid_claim a).2,.intrinsic,rfl⟩

theorem checked_iff {p : Program} : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  rcases p with ⟨response,a,expected⟩
  rintro ⟨_,out,done,kind,_⟩
  change a.run (ops response) initial proxy = some out at done
  change Matches expected out at kind
  cases response with
  | raises =>
    rw [(abrupt a).2] at done
    cases done
    cases kind
    rfl
  | returns b =>
    have fail : a.run (ops (.returns b)) initial proxy = some (.typeError,initial) := by
      cases b
      · exact (refusal a).2
      · exact (invalid_claim a).2
    rw [fail] at done
    cases done
    cases kind
    rfl

end JsProof.Test262.PreventAbrupt
