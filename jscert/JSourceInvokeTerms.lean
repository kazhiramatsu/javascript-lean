import JSourceInvokeOrder

/-! Typed list spines and the accumulator used in JsPrettyRules.v 4848–4862.
JSRef builds the reverse accumulator in run_list_expr (JsInterpreter.v
1865). The relation consumes the same head but appends to the end,
as in JsCorrectness.v 3101. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {a : E (.seq .t_value)} {q : E (.request (.seq .t_value))}
  {reply : E (.reply (.seq .t_value))} {item : E .t_value}

def terms : List (E .t_expr) → E (.seq .t_expr)
  | [] => F.nil_0
  | p :: es => F.sym47 p (terms es)

def tree (es : List (E .t_expr)) := ls (es.map Subtype.val)

theorem Ordered.clean (h : Ordered cfg cx st es post vs) : (tree es).ok = true := by
  induction h with
  | nil => exact Catch.nil_ok
  | cons step _ ih =>
    simpa only [tree,ls,List.map_cons,T.ok,List.all_cons,step.source.clean,Bool.true_and] using ih

theorem Ordered.code (h : Ordered cfg cx st es post vs) : (terms es).val = tree es := by
  induction h with
  | nil => exact nil_eq
  | @cons st mid post p v es vs step tail ih =>
    change op {} "::" [p.val,(terms es).val] = _
    rw [ih]
    exact compute_eq r47 (both_ok step.source.clean tail.clean) rfl

theorem read_cons {head : E .t_expr} (seen : (F.sym47 head xs).val = tree (p :: es)) :
    head = p ∧ xs.val = tree es := by
  obtain ⟨h,t,k⟩ := cons_view (a := head.val) (tail := xs.val) seen
    (q := p.val) (xs := es.map Subtype.val) rfl
  exact ⟨Subtype.ext h,(Shape.list_form xs.property rfl k).trans (congrArg ls t)⟩

theorem nonempty {head : E .t_expr} : (F.sym47 head xs).val ≠ tree [] := by
  intro eq
  change op {} "::" [head.val,xs.val] = .node "list" [] at eq
  rw [compute_eq (v := ls (head.val :: xs.val.args)) r47 (node_inputs eq) rfl] at eq
  cases eq

theorem not_nil : (@F.nil_0 .t_expr).val ≠ tree (p :: es) := by
  rw [nil_eq]
  intro eq
  cases eq

theorem snoc (acc : Formal.Values st.val prior) (aEq : a.val = Formal.argv prior)
    (itemEq : item.val = .val v) :
    (F.sym38 a item).val = Formal.argv (prior ++ [v]) := by
  change op {} "&" [a.val,item.val] = _
  rw [aEq,itemEq]
  rw [compute_eq (v := ls ((Formal.argv prior).args ++ [.val v]))
      r38 (both_ok acc.list.2 (by simp [T.ok])) rfl]
  simp [Formal.argv,ls,T.args]

theorem returned (state : StateOK st.val) (live : Formal.Values st.val vs)
    (eq : args.val = Formal.argv vs) :
    (F.ret_2 st args).val = answer st.val (Formal.argv vs) := by
  change op {} "ret" [st.val,args.val] = _
  rw [eq]
  exact compute_eq r486 (both_ok state.clean live.list.2) rfl

theorem receipt (state : StateOK st.val) (live : Formal.Values st.val vs) :
    (answer st.val (Formal.argv vs)).ok = true := by
  unfold answer
  rw [T.ok]
  exact both_ok state.clean live.list.2

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Ordered.clean
#print axioms JsProof.JSCert.Source.Invoke.Ordered.code
#print axioms JsProof.JSCert.Source.Invoke.read_cons
#print axioms JsProof.JSCert.Source.Invoke.nonempty
#print axioms JsProof.JSCert.Source.Invoke.not_nil
#print axioms JsProof.JSCert.Source.Invoke.snoc
#print axioms JsProof.JSCert.Source.Invoke.returned
#print axioms JsProof.JSCert.Source.Invoke.receipt
