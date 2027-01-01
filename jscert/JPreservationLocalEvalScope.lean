import JPreservationLocalEvalLayout

/-!
Unlike catch, strict eval redirects *both* environment chains to the
new location. JsCommon.execution_ctx_with_lex_same retains the caller's
strictness bit and receiver. In particular allocation alone does not
establish that bit for an explicit strict directive in sloppy code.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}

theorem eval_context (state : StateOK s) (caller : Context s c) (a : Allocation s n) :
    Context (Catch.opened s n) (evalContext c n) := by
  cases caller with
  | mk strict chain _ _ recv =>
    exact .mk strict (chain.push a _) (chain.push a _) ⟨[],rfl⟩
      (recv.later ((env_frame a _).later state))

theorem eval_fields (caller : Context s c) (n : Nat) :
    (evalContext c n).atN 0 = Catch.chain c n ∧
    (evalContext c n).atN 1 = Catch.chain c n ∧
    (evalContext c n).atN 2 = c.atN 2 ∧
    (evalContext c n).atN 3 = c.atN 3 := by
  cases caller
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem FreshEval.layout (h : FreshEval st cx n) :
    Layout st cx true (Catch.pushed cx n) h.store (inEval cx n) := by
  have holdsTrue : holds (Branch.bit true) := rfl
  refine ⟨h.state,h.context,h.scope.open_state,?_,(env_frame h.alloc _).later h.state,?_,?_,?_⟩
  · rw [h.ctx_eq]
    exact eval_context h.state h.context h.alloc
  · rw [Catch.pushed_eq h.scope]
    exact Catch.chain_clean h.state h.context n
  · unfold choose
    rw [ite_eq_left holdsTrue]
    apply Subtype.ext
    change op {} "," [(Catch.pushed cx n).val,Catch.opened st.val n] =
      op {} "lexical_env_alloc_decl" [st.val,op {} "execution_ctx_lexical_env" [cx.val]]
    rw [Catch.pushed_eq h.scope,h.scope.lex]
    exact Catch.scope_pair h.scope
  · unfold choose
    rw [ite_eq_left holdsTrue]
    rfl

theorem FreshEval.record (h : FreshEval st cx n) :
    Record h.store.val (index n) nilV := ⟨h.scope.open_state,Catch.opened_read h.alloc⟩

theorem FreshEval.head (h : FreshEval st cx n) :
    F.execution_ctx_variable_env_1 (inEval cx n) = Catch.pushed cx n := by
  apply Subtype.ext
  change op {} _ [(inEval cx n).val] = _
  rw [compute_eq (v := (inEval cx n).val.atN 1)
      r191 (single_ok (h.layout.context.clean h.layout.state)) rfl,
    h.ctx_eq,Catch.pushed_eq h.scope]
  exact (eval_fields h.context n).2.1

theorem FreshEval.lexical (h : FreshEval st cx n) :
    ((inEval cx n).val.atN 0).args = index n :: (cx.val.atN 0).args := by
  rw [h.ctx_eq,(eval_fields h.context n).1]
  rfl

theorem FreshEval.inherits (h : FreshEval st cx n) :
    (inEval cx n).val.atN 2 = cx.val.atN 2 ∧ (inEval cx n).val.atN 3 = cx.val.atN 3 := by
  rw [h.ctx_eq]
  exact (eval_fields h.context n).2.2

theorem FreshEval.probe (h : FreshEval st cx n) :
    Asked cfg h.store (inEval cx n) (index n) (units arguments) false :=
  h.record.skipped arguments_name rfl

end JsProof.JSCert.Typed.Invariant.Local
