import JPreservationCanonicalBranch
import JPreservationLoopExample

/-!
Two consequences for the statement calculus. A single atom can select
arbitrary effectful arms, and a number test can either skip a throwing
body or preserve its post-store and exception. No uniqueness of the
untyped representation is assumed in either theorem.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {st : St} {cx : Ctx} {e p v t r u a : T}

theorem Branch.select_atom (bridge : Projects (Execution.Derives cfg))
    (expr : Atom cx.val e v) {q : T} (left : Effect cfg st.val cx.val p t r)
    (right : Effect cfg st.val cx.val q u a) :
    Effect cfg st.val cx.val (.node "stat_if" [e,p,present q])
      (if truth v then t else u) (if truth v then r else a) := by
  have test := atomic_all (st := st) (cx := cx) expr left.state left.context bridge
  cases hit : truth v with
  | false =>
    rw [hit] at test
    exact compose test (.negative left.source left.statement right)
  | true =>
    rw [hit] at test
    exact compose test (.positive left (.some right.source) (optional right.source right.statement))

namespace Loop

def numeric (n : Values.Number) :=
  T.node "expr_literal" [.node "literal_number" [num n]]

theorem numeric_test (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (n : Values.Number) :
    Branch.Test cfg st.val cx.val (numeric n) st.val n.truth :=
  Branch.atomic_all (st := st) (cx := cx) (.literal (.number n)) hs hc bridge

theorem numeric_halt (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (source : Source .t_stat p)
    (typed : Has .t_stat p) (n : Values.Number)
    (stop : n = .nan ∨ n = .posZero ∨ n = .negZero) :
    Effect cfg st.val cx.val (loop plain (numeric n) p) st.val (result "normal" emptyRV) := by
  have test := numeric_test (st := st) (cx := cx) bridge hs hc n
  have isFalse : n.truth = false := by rcases stop with rfl | rfl | rfl <;> rfl
  rw [isFalse] at test
  exact (Schedule.halt test).effect
    ⟨⟨plain_source,test.source,source,plain_typed,test.expression,typed⟩,
     hs,st.property,hc,cx.property,.empty⟩

theorem numeric_raise (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg st.val cx.val p t (result "throw" v)) (n : Values.Number)
    (go : n ≠ .nan ∧ n ≠ .posZero ∧ n ≠ .negZero) :
    Effect cfg st.val cx.val (loop plain (numeric n) p) t (result "throw" v) := by
  have test := numeric_test (st := st) (cx := cx) bridge body.state body.context n
  rw [(Values.Number.truth_iff n).mpr go] at test
  have step : Iteration cfg st.val cx.val (numeric n) p t (result "throw" v) :=
    ⟨_,test,body⟩
  exact (Schedule.escape step (l := plain) rfl).effect
    ⟨⟨plain_source,test.source,body.source,plain_typed,test.expression,body.statement⟩,
     body.state,st.property,body.context,cx.property,.empty⟩

/-- Integral numeric literals really do violate the former sufficient condition. -/
theorem integer_not_unique (i : Int) : ¬UniqueRaw (num (.ofInt i)) := fun h => h i rfl

end Loop
end JsProof.JSCert.Typed.Invariant
