import JPreservationResult

/-!
Rules with no recursive semantic premises. All equality conclusions here
are about the concrete operation assigned to the typed constructor.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s t c e o l v x y w z : T}

theorem Literal.convert (h : Literal l v) :
    op {} "value_prim" [op {} "convert_literal_to_prim" [l]] = v := by
  have cv : op {} "convert_literal_to_prim" [l] = v := by
    apply compute_eq r150 (single_ok h.source.clean)
    cases h <;> rfl
  rw [cv]
  apply compute_eq r1016 (single_ok h.value.clean)
  cases h <;> rfl

theorem literal_action
    (hv : x = op {} "value_prim" [op {} "convert_literal_to_prim" [l]]) :
    Agrees s c (op {} "expr_literal" [l])
      (op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_value" [x]]]) := by
  refine onNode .literal [l] r256 ?_
  intro ys post hs _ pred args
  cases pred with
  | @literal l' v' h =>
    have eq := singleton args
    subst l'
    rw [hv,h.convert]
    have val : Value s v' := .primitive h.value
    have res := emit_value (v := v') hs (by rw [Value_asVal val]; exact val)
    rw [Value_asVal val] at res
    exact res

theorem receiver_action (hv : x = op {} "execution_ctx_this_binding" [c]) :
    Agrees s c (op {} "expr_this" [])
      (op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_value" [x]]]) := by
  refine onNode .exprThis [] r277 ?_
  intro ys post hs hc pred _
  cases pred
  have got : op {} "execution_ctx_this_binding" [c] = c.atN 2 :=
    compute_eq r190 (single_ok (hc.clean hs)) rfl
  rw [hv,got]
  have res := emit_value (v := c.atN 2) hs (by rw [Value_asVal hc.receiver]; exact hc.receiver)
  rw [Value_asVal hc.receiver] at res
  exact res

theorem debugger_action :
    Agrees s c (op {} "stat_debugger" [])
      (op {} "out_ter" [s,op {} "res_empty" []]) := by
  refine onNode .debuggerStmt [] r909 ?_
  intro ys post hs _ pred _
  cases pred
  have eq : op {} "res_empty" [] = result "normal" emptyRV := compute_eq r469 rfl rfl
  rw [eq]
  exact emit hs (.normal .empty)

theorem break_action :
    Agrees s c (op {} "stat_break" [l])
      (op {} "out_ter" [s,op {} "res_break" [l]]) := by
  refine onNode .stop [l] r907 ?_
  intro ys post hs _ pred args
  cases pred with
  | @stopped l' label =>
    have same := singleton args
    subst l'
    have eq : op {} "res_break" [l] = result "break" emptyRV l :=
      compute_eq r467 (single_ok label.clean) rfl
    rw [eq]
    exact emit hs (.stopped (.inl rfl) label)

theorem continue_action :
    Agrees s c (op {} "stat_continue" [l])
      (op {} "out_ter" [s,op {} "res_continue" [l]]) := by
  refine onNode .skip [l] r908 ?_
  intro ys post hs _ pred args
  cases pred with
  | @continued l' label =>
    have same := singleton args
    subst l'
    have eq : op {} "res_continue" [l] = result "continue" emptyRV l :=
      compute_eq r468 (single_ok label.clean) rfl
    rw [eq]
    exact emit hs (.continued (.inl rfl) label)

theorem no_return_action :
    Agrees s c (op {} "stat_return" [op {} "None" []])
      (op {} "out_ter" [s,op {} "res_return"
        [op {} "resvalue_value" [op {} "value_prim" [op {} "undef" []]]]]) := by
  refine onNode .returned [op {} "None" []] r936 ?_
  intro ys post hs _ pred args
  cases pred with
  | returned =>
    have a : op {} "undef" [] = undef := compute_eq r1012 rfl rfl
    have b : op {} "value_prim" [undef] = undef :=
      compute_eq r1016 (single_ok (Primitive.clean .undef)) rfl
    rw [a,b]
    exact emit_return (v := undef) hs (.primitive .undef)
  | returnExpr =>
    have bad := (unwrap r69 (singleton args)).1
    exact False.elim ((by decide : ("None" : String) ≠ "Some") bad)

theorem resume_action : Agrees s c (op {} "spec_returns" [o]) o := by
  refine onNode .resume [o] r856 ?_
  intro ys post _ _ pred args
  cases pred
  exact singleton args

theorem cleanup_action :
    Agrees s c (op {} "stat_try_5" [x,op {} "out_ter" [t,op {} "res_normal" [y]]])
      (op {} "out_ter" [t,x]) := by
  refine onNode .cleanup [x,op {} "out_ter" [t,op {} "res_normal" [y]]] r967 ?_
  intro ys post _ _ pred args
  cases pred with
  | @cleanup t' r' v' saved ht frame _ =>
    have eq := pair_args args
    have same := (read_normal eq.2).1
    rw [same,eq.1]
    exact emit ht (saved.later frame)

theorem nil_action :
    Agrees s c (op {} "prog_intro" [x,op {} "nil" []])
      (op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_empty" []]]) := by
  refine onNode .program [x,op {} "nil" []] r445 ?_
  intro ys post hs _ pred _
  cases pred
  have e : op {} "resvalue_empty" [] = emptyRV := node_eq r482 rfl
  rw [e]
  exact emit_normal hs .empty

theorem cons_action :
    Agrees s c (op {} "prog_intro" [x,op {} "&" [y,z]]) o := by
  refine onNode .program [x,op {} "&" [y,z]] r445 ?_
  intro ys post _ _ pred args
  cases pred
  have bad := (pair_args args).2
  have eq : op {} "&" [y,z] = ls (y.args ++ [z]) :=
    compute_eq r38 (node_inputs bad) rfl
  rw [eq] at bad
  have len := congrArg List.length (T.node.inj bad).2
  simp at len


end JsProof.JSCert.Typed.Invariant.Window
