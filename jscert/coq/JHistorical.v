(* Generated from the original Coq 8.4 declarations by explicit.py. *)
Require JsPrettyRules.

Definition historical_red_javascript :
       JsSyntax.prog -> JsSyntax.out -> Prop
  := @JsPrettyRules.red_javascript.

Definition historical_red_prog :
       JsSyntax.state ->
       JsSyntax.execution_ctx ->
       JsPrettyInterm.ext_prog -> JsSyntax.out -> Prop
  := @JsPrettyRules.red_prog.

Definition historical_red_stat :
       JsSyntax.state ->
       JsSyntax.execution_ctx ->
       JsPrettyInterm.ext_stat -> JsSyntax.out -> Prop
  := @JsPrettyRules.red_stat.

Definition historical_red_expr :
       JsSyntax.state ->
       JsSyntax.execution_ctx ->
       JsPrettyInterm.ext_expr -> JsSyntax.out -> Prop
  := @JsPrettyRules.red_expr.

Definition historical_red_spec :
       forall T : Type,
       JsSyntax.state ->
       JsSyntax.execution_ctx ->
       JsPrettyInterm.ext_spec -> JsSyntax.specret T -> Prop
  := @JsPrettyRules.red_spec.

Definition historical_red_javascript_intro :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (p p' : JsSyntax.prog) (o o1 : JsSyntax.out),
       @eq JsSyntax.state S JsInit.state_initial ->
       @eq JsSyntax.prog p'
         (JsSyntaxInfos.add_infos_prog JsSyntax.strictness_false p) ->
       @eq JsSyntax.execution_ctx C
         (JsCommon.execution_ctx_initial
            (JsSyntaxAux.prog_intro_strictness p')) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst JsSyntax.codetype_global
            (@None JsSyntax.object_loc) p' (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_prog S C (JsPrettyInterm.javascript_1 o1 p') o ->
       JsPrettyRules.red_javascript p o
  := @JsPrettyRules.red_javascript_intro.

Definition historical_red_prog_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (extp : JsPrettyInterm.ext_prog) (o : JsSyntax.out),
       @eq (option JsSyntax.out) (JsPrettyInterm.out_of_ext_prog extp)
         (@Some JsSyntax.out o) ->
       JsPrettyInterm.abort o ->
       not (JsPrettyInterm.abort_intercepted_prog extp) ->
       JsPrettyRules.red_prog S C extp o
  := @JsPrettyRules.red_prog_abort.

Definition historical_red_javascript_intro_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (p : JsSyntax.prog) (o : JsSyntax.out),
       JsPrettyRules.red_prog S' C (JsPrettyInterm.prog_basic p) o ->
       JsPrettyRules.red_prog S C
         (JsPrettyInterm.javascript_1 (JsSyntax.out_void S') p) o
  := @JsPrettyRules.red_javascript_intro_1.

Definition historical_red_prog_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (str : JsSyntax.strictness_flag),
       JsPrettyRules.red_prog S C
         (JsPrettyInterm.prog_basic
            (JsSyntax.prog_intro str (@nil JsSyntax.element)))
         (JsSyntax.out_ter S (JsSyntax.res_normal JsSyntax.resvalue_empty))
  := @JsPrettyRules.red_prog_nil.

Definition historical_red_prog_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (str : JsSyntax.strictness_flag) (el : JsSyntax.element)
         (els : list JsSyntax.element) (o1 o : JsSyntax.out),
       JsPrettyRules.red_prog S C
         (JsPrettyInterm.prog_basic (JsSyntax.prog_intro str els)) o1 ->
       JsPrettyRules.red_prog S C (JsPrettyInterm.prog_1 o1 el) o ->
       JsPrettyRules.red_prog S C
         (JsPrettyInterm.prog_basic
            (JsSyntax.prog_intro str
               (@LibList.append JsSyntax.element els
                  (@cons JsSyntax.element el (@nil JsSyntax.element))))) o
  := @JsPrettyRules.red_prog_cons.

Definition historical_red_prog_1_funcdecl :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (name : String.string)
         (args : list String.string) (bd : JsSyntax.funcbody),
       JsPrettyRules.red_prog S0 C
         (JsPrettyInterm.prog_1 (JsSyntax.out_ter S (JsSyntax.res_normal rv))
            (JsSyntax.element_func_decl name args bd))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_prog_1_funcdecl.

Definition historical_red_prog_1_stat :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t) o1 ->
       JsPrettyRules.red_prog S C (JsPrettyInterm.prog_2 rv o1) o ->
       JsPrettyRules.red_prog S0 C
         (JsPrettyInterm.prog_1 (JsSyntax.out_ter S (JsSyntax.res_normal rv))
            (JsSyntax.element_stat t)) o
  := @JsPrettyRules.red_prog_1_stat.

Definition historical_red_prog_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R R' : JsSyntax.res) (rv : JsSyntax.resvalue),
       @eq JsSyntax.res R' (JsCommon.res_overwrite_value_if_empty rv R) ->
       JsPrettyRules.red_prog S0 C
         (JsPrettyInterm.prog_2 rv (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S R')
  := @JsPrettyRules.red_prog_2.

Definition historical_red_stat_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (extt : JsPrettyInterm.ext_stat) (o : JsSyntax.out),
       @eq (option JsSyntax.out) (JsPrettyInterm.out_of_ext_stat extt)
         (@Some JsSyntax.out o) ->
       JsPrettyInterm.abort o ->
       not (JsPrettyInterm.abort_intercepted_stat extt) ->
       JsPrettyRules.red_stat S C extt o
  := @JsPrettyRules.red_stat_abort.

Definition historical_red_stat_block_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_block (@nil JsSyntax.stat)))
         (JsSyntax.out_ter S (JsSyntax.res_normal JsSyntax.resvalue_empty))
  := @JsPrettyRules.red_stat_block_nil.

Definition historical_red_stat_block_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t : JsSyntax.stat) (ts : list JsSyntax.stat)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_block_1 o1 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_block
               (@LibList.append JsSyntax.stat ts
                  (@cons JsSyntax.stat t (@nil JsSyntax.stat))))) o
  := @JsPrettyRules.red_stat_block_cons.

Definition historical_red_stat_block_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_block_2 rv o1) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_block_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) t) o
  := @JsPrettyRules.red_stat_block_1.

Definition historical_red_stat_block_2_throw :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (rv : JsSyntax.resvalue),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_block_2 rv (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_block_2_throw.

Definition historical_red_stat_block_2_not_throw :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R R' : JsSyntax.res) (rv : JsSyntax.resvalue),
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw) ->
       @eq JsSyntax.res R' (JsCommon.res_overwrite_value_if_empty rv R) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_block_2 rv (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S R')
  := @JsPrettyRules.red_stat_block_2_not_throw.

Definition historical_red_stat_var_decl_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_var_decl
               (@nil (prod String.string (option JsSyntax.expr)))))
         (JsSyntax.out_ter S JsSyntax.res_empty)
  := @JsPrettyRules.red_stat_var_decl_nil.

Definition historical_red_stat_var_decl_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o o1 : JsSyntax.out)
         (d : prod String.string (option JsSyntax.expr))
         (ds : list (prod String.string (option JsSyntax.expr))),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_var_decl_item d) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_var_decl_1 o1 ds) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_var_decl
               (@cons (prod String.string (option JsSyntax.expr)) d ds))) o
  := @JsPrettyRules.red_stat_var_decl_cons.

Definition historical_red_stat_var_decl_1 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ds : list (prod String.string (option JsSyntax.expr)))
         (o : JsSyntax.out) (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_var_decl ds)) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_var_decl_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) ds) o
  := @JsPrettyRules.red_stat_var_decl_1.

Definition historical_red_stat_var_decl_item_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_var_decl_item
            (@pair JsSyntax.prop_name (option JsSyntax.expr) x
               (@None JsSyntax.expr)))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string x))))
  := @JsPrettyRules.red_stat_var_decl_item_none.

Definition historical_red_stat_var_decl_item_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (e : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.ref) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_identifier_resolution C x) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_var_decl_item_1 x y1 e) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_var_decl_item
            (@pair JsSyntax.prop_name (option JsSyntax.expr) x
               (@Some JsSyntax.expr e))) o
  := @JsPrettyRules.red_stat_var_decl_item_some.

Definition historical_red_stat_var_decl_item_1 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (e : JsSyntax.expr)
         (r : JsSyntax.ref) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_var_decl_item_2 x r y1) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_var_decl_item_1 x
            (@JsSyntax.ret JsSyntax.ref S r) e) o
  := @JsPrettyRules.red_stat_var_decl_item_1.

Definition historical_red_stat_var_decl_item_2 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (v : JsSyntax.value) (o o1 : JsSyntax.out)
         (x : JsSyntax.prop_name),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) v) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_var_decl_item_3 x o1)
         o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_var_decl_item_2 x r
            (@JsSyntax.ret JsSyntax.value S v)) o
  := @JsPrettyRules.red_stat_var_decl_item_2.

Definition historical_red_stat_var_decl_item_3 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_var_decl_item_3 x (JsSyntax.out_void S))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string x))))
  := @JsPrettyRules.red_stat_var_decl_item_3.

Definition historical_red_stat_expr :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_expr_1 y1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_expr e)) o
  := @JsPrettyRules.red_stat_expr.

Definition historical_red_stat_expr_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_expr_1 (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_stat_expr_1.

Definition historical_red_stat_if :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 : JsSyntax.expr) (t2 : JsSyntax.stat)
         (t3opt : option JsSyntax.stat)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_boolean e1) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_if_1 y1 t2 t3opt) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_if e1 t2 t3opt)) o
  := @JsPrettyRules.red_stat_if.

Definition historical_red_stat_if_1_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t2 : JsSyntax.stat) (t3opt : option JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t2) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_if_1
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool true))) t2 t3opt) o
  := @JsPrettyRules.red_stat_if_1_true.

Definition historical_red_stat_if_1_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t2 t3 : JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t3) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_if_1
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool false))) t2
            (@Some JsSyntax.stat t3)) o
  := @JsPrettyRules.red_stat_if_1_false.

Definition historical_red_stat_if_1_false_implicit :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t2 : JsSyntax.stat),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_if_1
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool false))) t2
            (@None JsSyntax.stat))
         (JsSyntax.out_ter S (JsSyntax.res_normal JsSyntax.resvalue_empty))
  := @JsPrettyRules.red_stat_if_1_false_implicit.

Definition historical_red_stat_do_while :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_1 labs t1 e2 JsSyntax.resvalue_empty)
         o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_do_while labs t1 e2)) o
  := @JsPrettyRules.red_stat_do_while.

Definition historical_red_stat_do_while_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t1) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_2 labs t1 e2 rv o1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_1 labs t1 e2 rv) o
  := @JsPrettyRules.red_stat_do_while_1.

Definition historical_red_stat_do_while_2 :
       forall (rv : JsSyntax.resvalue) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (labs : JsSyntax.label_set)
         (t1 : JsSyntax.stat) (e2 : JsSyntax.expr)
         (rv_old : JsSyntax.resvalue) (R : JsSyntax.res)
         (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv
         match
           LibLogic.classicT
             (@eq JsSyntax.resvalue (JsSyntax.res_value R)
                JsSyntax.resvalue_empty) return JsSyntax.resvalue
         with
         | left _ => rv_old
         | right _ => JsSyntax.res_value R
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_3 labs t1 e2 rv R) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_do_while_2 labs t1 e2 rv_old
            (JsSyntax.out_ter S R)) o
  := @JsPrettyRules.red_stat_do_while_2.

Definition historical_red_stat_do_while_3_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       and
         (@eq JsSyntax.restype (JsSyntax.res_type R)
            JsSyntax.restype_continue)
         (LibReflect.istrue (JsCommon.res_label_in R labs)) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_6 labs t1 e2 rv) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_3 labs t1 e2 rv R) o
  := @JsPrettyRules.red_stat_do_while_3_continue.

Definition historical_red_stat_do_while_3_not_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       not
         (and
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_continue)
            (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_4 labs t1 e2 rv R) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_3 labs t1 e2 rv R) o
  := @JsPrettyRules.red_stat_do_while_3_not_continue.

Definition historical_red_stat_do_while_4_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res),
       and
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_break)
         (LibReflect.istrue (JsCommon.res_label_in R labs)) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_4 labs t1 e2 rv R)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_do_while_4_break.

Definition historical_red_stat_do_while_4_not_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       not
         (and
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_break)
            (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_5 labs t1 e2 rv R) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_4 labs t1 e2 rv R) o
  := @JsPrettyRules.red_stat_do_while_4_not_break.

Definition historical_red_stat_do_while_5_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res),
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_5 labs t1 e2 rv R)
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_do_while_5_abort.

Definition historical_red_stat_do_while_5_normal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_6 labs t1 e2 rv) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_5 labs t1 e2 rv R) o
  := @JsPrettyRules.red_stat_do_while_5_normal.

Definition historical_red_stat_do_while_6 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_boolean e2) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_7 labs t1 e2 rv y1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_6 labs t1 e2 rv) o
  := @JsPrettyRules.red_stat_do_while_6.

Definition historical_red_stat_do_while_7_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_do_while_7 labs t1 e2 rv
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_do_while_7_false.

Definition historical_red_stat_do_while_7_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (t1 : JsSyntax.stat)
         (e2 : JsSyntax.expr) (rv : JsSyntax.resvalue)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_do_while_1 labs t1 e2 rv) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_do_while_7 labs t1 e2 rv
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool true)))) o
  := @JsPrettyRules.red_stat_do_while_7_true.

Definition historical_red_stat_while :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_1 labs e1 t2 JsSyntax.resvalue_empty) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_while labs e1 t2)) o
  := @JsPrettyRules.red_stat_while.

Definition historical_red_stat_while_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_boolean e1) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_2 labs e1 t2 rv y1) o ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_while_1 labs e1 t2 rv)
         o
  := @JsPrettyRules.red_stat_while_1.

Definition historical_red_stat_while_2_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_while_2 labs e1 t2 rv
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_while_2_false.

Definition historical_red_stat_while_2_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t2) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_3 labs e1 t2 rv o1) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_while_2 labs e1 t2 rv
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool true)))) o
  := @JsPrettyRules.red_stat_while_2_true.

Definition historical_red_stat_while_3 :
       forall (rv : JsSyntax.resvalue) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (labs : JsSyntax.label_set)
         (e1 : JsSyntax.expr) (t2 : JsSyntax.stat)
         (rv' : JsSyntax.resvalue) (R : JsSyntax.res)
         (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv'
         match
           LibLogic.classicT
             (not
                (@eq JsSyntax.resvalue (JsSyntax.res_value R)
                   JsSyntax.resvalue_empty)) return JsSyntax.resvalue
         with
         | left _ => JsSyntax.res_value R
         | right _ => rv
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_4 labs e1 t2 rv' R) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_while_3 labs e1 t2 rv (JsSyntax.out_ter S R)) o
  := @JsPrettyRules.red_stat_while_3.

Definition historical_red_stat_while_4_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       and
         (@eq JsSyntax.restype (JsSyntax.res_type R)
            JsSyntax.restype_continue)
         (LibReflect.istrue (JsCommon.res_label_in R labs)) ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_while_1 labs e1 t2 rv)
         o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_4 labs e1 t2 rv R) o
  := @JsPrettyRules.red_stat_while_4_continue.

Definition historical_red_stat_while_4_not_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       not
         (and
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_continue)
            (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_5 labs e1 t2 rv R) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_4 labs e1 t2 rv R) o
  := @JsPrettyRules.red_stat_while_4_not_continue.

Definition historical_red_stat_while_5_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res),
       and
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_break)
         (LibReflect.istrue (JsCommon.res_label_in R labs)) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_5 labs e1 t2 rv R)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_while_5_break.

Definition historical_red_stat_while_5_not_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       not
         (and
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_break)
            (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_6 labs e1 t2 rv R) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_5 labs e1 t2 rv R) o
  := @JsPrettyRules.red_stat_while_5_not_break.

Definition historical_red_stat_while_6_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res),
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_6 labs e1 t2 rv R)
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_while_6_abort.

Definition historical_red_stat_while_6_normal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (t2 : JsSyntax.stat) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (o : JsSyntax.out),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_while_1 labs e1 t2 rv)
         o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_while_6 labs e1 t2 rv R) o
  := @JsPrettyRules.red_stat_while_6_normal.

Definition historical_red_stat_for_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs JsSyntax.resvalue_empty eo2 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_for labs (@None JsSyntax.expr) eo2 eo3 t)) o
  := @JsPrettyRules.red_stat_for_none.

Definition historical_red_stat_for_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (e1 : JsSyntax.expr)
         (eo2 eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out) (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e1) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_1 labs y1 eo2 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_for labs (@Some JsSyntax.expr e1) eo2 eo3 t)) o
  := @JsPrettyRules.red_stat_for_some.

Definition historical_red_stat_for_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (v : JsSyntax.value)
         (eo2 eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs JsSyntax.resvalue_empty eo2 eo3 t) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_1 labs (@JsSyntax.ret JsSyntax.value S v)
            eo2 eo3 t) o
  := @JsPrettyRules.red_stat_for_1.

Definition historical_red_stat_for_2_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_4 labs rv (@None JsSyntax.expr) eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs rv (@None JsSyntax.expr) eo3 t) o
  := @JsPrettyRules.red_stat_for_2_none.

Definition historical_red_stat_for_2_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (e2 : JsSyntax.expr) (eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_boolean e2) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_3 labs rv e2 y1 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs rv (@Some JsSyntax.expr e2) eo3 t) o
  := @JsPrettyRules.red_stat_for_2_some.

Definition historical_red_stat_for_3_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (e2 : JsSyntax.expr) (eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_3 labs rv e2
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool false))) eo3 t)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_for_3_false.

Definition historical_red_stat_for_3_not_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (e2 : JsSyntax.expr) (v : JsSyntax.value)
         (eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out),
       not
         (@eq JsSyntax.value v
            (JsSyntax.value_prim (JsSyntax.prim_bool false))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_4 labs rv (@Some JsSyntax.expr e2) eo3 t) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_3 labs rv e2 (JsPrettyInterm.vret S v) eo3
            t) o
  := @JsPrettyRules.red_stat_for_3_not_false.

Definition historical_red_stat_for_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (eo2 eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_5 labs rv eo2 o1 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_4 labs rv eo2 eo3 t) o
  := @JsPrettyRules.red_stat_for_4.

Definition historical_red_stat_for_5 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv rv' : JsSyntax.resvalue)
         (R : JsSyntax.res) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv'
         match
           LibLogic.classicT
             (not
                (@eq JsSyntax.resvalue (JsSyntax.res_value R)
                   JsSyntax.resvalue_empty)) return JsSyntax.resvalue
         with
         | left _ => JsSyntax.res_value R
         | right _ => rv
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_6 labs rv' eo2 eo3 t R) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_5 labs rv eo2 (JsSyntax.out_ter S R) eo3 t)
         o
  := @JsPrettyRules.red_stat_for_5.

Definition historical_red_stat_for_6_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat),
       and
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_break)
         (LibReflect.istrue (JsCommon.res_label_in R labs)) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_6 labs rv eo2 eo3 t R)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_for_6_break.

Definition historical_red_stat_for_6_not_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out),
       or
         (not
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_break))
         (not (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_7 labs rv eo2 eo3 t R) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_6 labs rv eo2 eo3 t R) o
  := @JsPrettyRules.red_stat_for_6_not_break.

Definition historical_red_stat_for_7_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat),
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal) ->
       or
         (not
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_continue))
         (not (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_7 labs rv eo2 eo3 t R)
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_for_7_abort.

Definition historical_red_stat_for_7_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (eo2 eo3 : option JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out),
       or
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal)
         (and
            (@eq JsSyntax.restype (JsSyntax.res_type R)
               JsSyntax.restype_continue)
            (LibReflect.istrue (JsCommon.res_label_in R labs))) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_8 labs rv eo2 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_7 labs rv eo2 eo3 t R) o
  := @JsPrettyRules.red_stat_for_7_continue.

Definition historical_red_stat_for_8_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (eo2 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs rv eo2 (@None JsSyntax.expr) t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_8 labs rv eo2 (@None JsSyntax.expr) t) o
  := @JsPrettyRules.red_stat_for_8_none.

Definition historical_red_stat_for_8_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (eo2 : option JsSyntax.expr) (e3 : JsSyntax.expr)
         (t : JsSyntax.stat) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e3) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_9 labs rv eo2 e3 y1 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_8 labs rv eo2 (@Some JsSyntax.expr e3) t) o
  := @JsPrettyRules.red_stat_for_8_some.

Definition historical_red_stat_for_9 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set) (rv : JsSyntax.resvalue)
         (v : JsSyntax.value) (eo2 : option JsSyntax.expr)
         (e3 : JsSyntax.expr) (t : JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs rv eo2 (@Some JsSyntax.expr e3) t) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_9 labs rv eo2 e3
            (JsPrettyInterm.vret S v) t) o
  := @JsPrettyRules.red_stat_for_9.

Definition historical_red_stat_for_var :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (labs : JsSyntax.label_set)
         (ds : list (prod String.string (option JsSyntax.expr)))
         (eo2 eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_var_decl ds)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_var_1 o1 labs eo2 eo3 t) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_for_var labs ds eo2 eo3 t))
         o
  := @JsPrettyRules.red_stat_for_var.

Definition historical_red_stat_for_var_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (labs : JsSyntax.label_set)
         (eo2 eo3 : option JsSyntax.expr) (t : JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_for_2 labs JsSyntax.resvalue_empty eo2 eo3 t) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_for_var_1 (JsSyntax.out_ter S R) labs eo2 eo3 t)
         o
  := @JsPrettyRules.red_stat_for_var_1.

Definition historical_red_stat_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lab : JsSyntax.label),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_continue lab))
         (JsSyntax.out_ter S (JsSyntax.res_continue lab))
  := @JsPrettyRules.red_stat_continue.

Definition historical_red_stat_break :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lab : JsSyntax.label),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_break lab))
         (JsSyntax.out_ter S (JsSyntax.res_break lab))
  := @JsPrettyRules.red_stat_break.

Definition historical_red_stat_return_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_return (@None JsSyntax.expr)))
         (JsSyntax.out_ter S
            (JsSyntax.res_return
               (JsSyntax.resvalue_value
                  (JsSyntax.value_prim JsSyntax.prim_undef))))
  := @JsPrettyRules.red_stat_return_none.

Definition historical_red_stat_return_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_return_1 y1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic
            (JsSyntax.stat_return (@Some JsSyntax.expr e))) o
  := @JsPrettyRules.red_stat_return_some.

Definition historical_red_stat_return_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_return_1 (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S
            (JsSyntax.res_return (JsSyntax.resvalue_value v)))
  := @JsPrettyRules.red_stat_return_1.

Definition historical_red_stat_with :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 : JsSyntax.expr) (t2 : JsSyntax.stat)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_object e1) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_with_1 t2 y1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_with e1 t2)) o
  := @JsPrettyRules.red_stat_with.

Definition historical_red_stat_with_1 :
       forall (S0 S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t2 : JsSyntax.stat) (l : JsSyntax.object_loc)
         (o : JsSyntax.out) (lex : JsSyntax.lexical_env)
         (lex' : list nat) (C' : JsSyntax.execution_ctx),
       @eq JsSyntax.lexical_env lex (JsSyntax.execution_ctx_lexical_env C) ->
       @eq (prod (list nat) JsSyntax.state)
         (@pair (list nat) JsSyntax.state lex' S')
         (JsCommon.lexical_env_alloc_object S lex l
            JsCommon.provide_this_true) ->
       @eq JsSyntax.execution_ctx C' (JsCommon.execution_ctx_with_lex C lex') ->
       JsPrettyRules.red_stat S' C' (JsPrettyInterm.stat_basic t2) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_with_1 t2
            (JsPrettyInterm.vret S (JsSyntax.value_object l))) o
  := @JsPrettyRules.red_stat_with_1.

Definition historical_red_stat_switch :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out) (sb : JsSyntax.switchbody)
         (labs : JsSyntax.label_set) (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_switch_1 y1 labs sb) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_switch labs e sb)) o
  := @JsPrettyRules.red_stat_switch.

Definition historical_red_stat_switch_1_nodefault :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (o o1 : JsSyntax.out)
         (scs : list JsSyntax.switchclause) (labs : JsSyntax.label_set),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_1 vi JsSyntax.resvalue_empty
            scs) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_switch_2 o1 labs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_1 (@JsSyntax.ret JsSyntax.value S vi)
            labs (JsSyntax.switchbody_nodefault scs)) o
  := @JsPrettyRules.red_stat_switch_1_nodefault.

Definition historical_red_stat_switch_1_default :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o o1 : JsSyntax.out) (vi : JsSyntax.value)
         (scs1 scs2 : list JsSyntax.switchclause) (ts1 : list JsSyntax.stat)
         (labs : JsSyntax.label_set),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 false vi
            JsSyntax.resvalue_empty scs1 ts1 scs2) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_switch_2 o1 labs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_1 (@JsSyntax.ret JsSyntax.value S vi)
            labs (JsSyntax.switchbody_withdefault scs1 ts1 scs2)) o
  := @JsPrettyRules.red_stat_switch_1_default.

Definition historical_red_stat_switch_2_break :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (rv : JsSyntax.resvalue)
         (lab : JsSyntax.label) (labs : JsSyntax.label_set),
       @eq JsSyntax.res R (JsSyntax.res_intro JsSyntax.restype_break rv lab) ->
       LibReflect.istrue (JsCommon.res_label_in R labs) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_2 (JsSyntax.out_ter S R) labs)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_switch_2_break.

Definition historical_red_stat_switch_2_normal :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (labs : JsSyntax.label_set),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_2
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) labs)
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_switch_2_normal.

Definition historical_red_stat_switch_nodefault_1_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_5 rv
            (@nil JsSyntax.switchclause)) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_1 vi rv
            (@nil JsSyntax.switchclause)) o
  := @JsPrettyRules.red_stat_switch_nodefault_1_nil.

Definition historical_red_stat_switch_nodefault_1_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (vi : JsSyntax.value)
         (rv : JsSyntax.resvalue) (ts : list JsSyntax.stat)
         (scs : list JsSyntax.switchclause) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_2 y1 vi rv ts scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_1 vi rv
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs)) o
  := @JsPrettyRules.red_stat_switch_nodefault_1_cons.

Definition historical_red_stat_switch_nodefault_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (vi v1 : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts : list JsSyntax.stat) (scs : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       @eq bool b (JsPreliminary.strict_equality_test v1 vi) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_3 b vi rv ts scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_nodefault_2
            (@JsSyntax.ret JsSyntax.value S v1) vi rv ts scs) o
  := @JsPrettyRules.red_stat_switch_nodefault_2.

Definition historical_red_stat_switch_nodefault_3_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause) (ts : list JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_1 vi rv scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_3 false vi rv ts scs) o
  := @JsPrettyRules.red_stat_switch_nodefault_3_false.

Definition historical_red_stat_switch_nodefault_3_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ts : list JsSyntax.stat) (o o1 : JsSyntax.out)
         (scs : list JsSyntax.switchclause) (vi : JsSyntax.value)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_4 o1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_3 true vi rv ts scs) o
  := @JsPrettyRules.red_stat_switch_nodefault_3_true.

Definition historical_red_stat_switch_nodefault_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (scs : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_5 rv scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_nodefault_4
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) scs) o
  := @JsPrettyRules.red_stat_switch_nodefault_4.

Definition historical_red_stat_switch_nodefault_5_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_5 rv
            (@nil JsSyntax.switchclause))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_switch_nodefault_5_nil.

Definition historical_red_stat_switch_nodefault_5_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ts : list JsSyntax.stat) (o o1 : JsSyntax.out)
         (scs : list JsSyntax.switchclause) (rv : JsSyntax.resvalue)
         (e : JsSyntax.expr),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_6 rv o1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_5 rv
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs)) o
  := @JsPrettyRules.red_stat_switch_nodefault_5_cons.

Definition historical_red_stat_switch_nodefault_6_normal :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (rv rv' : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause) (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv'
         match
           LibLogic.classicT
             (not
                (@eq JsSyntax.resvalue (JsSyntax.res_value R)
                   JsSyntax.resvalue_empty)) return JsSyntax.resvalue
         with
         | left _ => JsSyntax.res_value R
         | right _ => rv
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_nodefault_5 rv' scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_nodefault_6 rv
            (JsSyntax.out_ter S R) scs) o
  := @JsPrettyRules.red_stat_switch_nodefault_6_normal.

Definition historical_red_stat_switch_nodefault_6_abrupt :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R R' : JsSyntax.res) (scs : list JsSyntax.switchclause)
         (rv : JsSyntax.resvalue),
       JsSyntax.abrupt_res R ->
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw) ->
       @eq JsSyntax.res R' (JsCommon.res_overwrite_value_if_empty rv R) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_nodefault_6 rv
            (JsSyntax.out_ter S R) scs) (JsSyntax.out_ter S R')
  := @JsPrettyRules.red_stat_switch_nodefault_6_abrupt.

Definition historical_red_stat_switch_default_A_1_nil_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts1 : list JsSyntax.stat) (scs2 : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_5 vi rv ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 true vi rv
            (@nil JsSyntax.switchclause) ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_1_nil_true.

Definition historical_red_stat_switch_default_A_1_nil_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts1 : list JsSyntax.stat) (scs2 : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_1 vi rv ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 false vi rv
            (@nil JsSyntax.switchclause) ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_1_nil_false.

Definition historical_red_stat_switch_default_A_1_cons_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out) (vi : JsSyntax.value)
         (rv : JsSyntax.resvalue) (ts ts1 : list JsSyntax.stat)
         (scs scs2 : list JsSyntax.switchclause),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_4 rv vi ts scs ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 true vi rv
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs) ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_1_cons_true.

Definition historical_red_stat_switch_default_A_1_cons_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (vi : JsSyntax.value)
         (rv : JsSyntax.resvalue) (ts ts1 : list JsSyntax.stat)
         (scs scs2 : list JsSyntax.switchclause)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_2 y1 vi rv ts scs ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 false vi rv
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs) ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_1_cons_false.

Definition historical_red_stat_switch_default_A_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (vi v1 : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts : list JsSyntax.stat) (scs : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat) (scs2 : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       @eq bool b (JsPreliminary.strict_equality_test v1 vi) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_3 b vi rv ts scs ts1 scs2) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_A_2
            (@JsSyntax.ret JsSyntax.value S v1) vi rv ts scs ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_2.

Definition historical_red_stat_switch_default_A_3_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause) (ts ts1 : list JsSyntax.stat)
         (scs2 : list JsSyntax.switchclause) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 false vi rv scs ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_3 false vi rv ts scs ts1 scs2)
         o
  := @JsPrettyRules.red_stat_switch_default_A_3_false.

Definition historical_red_stat_switch_default_A_3_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause) (ts ts1 : list JsSyntax.stat)
         (scs2 : list JsSyntax.switchclause) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_4 rv vi ts scs ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_3 true vi rv ts scs ts1 scs2)
         o
  := @JsPrettyRules.red_stat_switch_default_A_3_true.

Definition historical_red_stat_switch_default_A_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (rv : JsSyntax.resvalue)
         (ts : list JsSyntax.stat) (scs : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat) (scs2 : list JsSyntax.switchclause)
         (o : JsSyntax.out) (vi : JsSyntax.value),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_5 rv o1 vi scs ts1 scs2) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_4 rv vi ts scs ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_4.

Definition historical_red_stat_switch_default_A_5 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv0 rv rv' : JsSyntax.resvalue)
         (scs scs2 : list JsSyntax.switchclause) (ts1 : list JsSyntax.stat)
         (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv'
         match
           LibLogic.classicT
             (not (@eq JsSyntax.resvalue rv JsSyntax.resvalue_empty))
           return JsSyntax.resvalue
         with
         | left _ => rv
         | right _ => rv0
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_A_1 true vi rv' scs ts1 scs2) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_A_5 rv0
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) vi scs ts1 scs2) o
  := @JsPrettyRules.red_stat_switch_default_A_5.

Definition historical_red_stat_switch_default_A_5_abrupt :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (R : JsSyntax.res) (scs scs2 : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat),
       JsSyntax.abrupt_res R ->
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_A_5 rv
            (JsSyntax.out_ter S R) vi scs ts1 scs2)
         (JsSyntax.out_ter S (JsCommon.res_overwrite_value_if_empty rv R))
  := @JsPrettyRules.red_stat_switch_default_A_5_abrupt.

Definition historical_red_stat_switch_default_B_1_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts1 : list JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_5 vi rv ts1
            (@nil JsSyntax.switchclause)) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_1 vi rv ts1
            (@nil JsSyntax.switchclause)) o
  := @JsPrettyRules.red_stat_switch_default_B_1_nil.

Definition historical_red_stat_switch_default_B_1_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out) (vi : JsSyntax.value)
         (rv : JsSyntax.resvalue) (ts ts1 : list JsSyntax.stat)
         (scs : list JsSyntax.switchclause)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_2 y1 vi rv ts ts1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_1 vi rv ts1
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs)) o
  := @JsPrettyRules.red_stat_switch_default_B_1_cons.

Definition historical_red_stat_switch_default_B_2 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (vi v1 : JsSyntax.value) (rv : JsSyntax.resvalue)
         (ts : list JsSyntax.stat) (scs : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat) (o : JsSyntax.out),
       @eq bool b (JsPreliminary.strict_equality_test v1 vi) ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_3 b vi rv ts ts1 scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_B_2
            (@JsSyntax.ret JsSyntax.value S v1) vi rv ts ts1 scs) o
  := @JsPrettyRules.red_stat_switch_default_B_2.

Definition historical_red_stat_switch_default_B_3_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause) (ts ts1 : list JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_1 vi rv ts1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_3 false vi rv ts ts1 scs) o
  := @JsPrettyRules.red_stat_switch_default_B_3_false.

Definition historical_red_stat_switch_default_B_3_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (rv : JsSyntax.resvalue)
         (ts : list JsSyntax.stat) (scs : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat) (o : JsSyntax.out)
         (vi : JsSyntax.value),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_4 o1 ts1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_B_3 true vi rv ts ts1 scs) o
  := @JsPrettyRules.red_stat_switch_default_B_3_true.

Definition historical_red_stat_switch_default_B_4 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (scs : list JsSyntax.switchclause)
         (ts1 : list JsSyntax.stat) (o : JsSyntax.out),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_7 rv scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_B_4
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) ts1 scs) o
  := @JsPrettyRules.red_stat_switch_default_B_4.

Definition historical_red_stat_switch_default_5 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o o1 : JsSyntax.out) (ts : list JsSyntax.stat)
         (vi : JsSyntax.value) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_6 o1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_5 vi rv ts scs) o
  := @JsPrettyRules.red_stat_switch_default_5.

Definition historical_red_stat_switch_default_6 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (rv : JsSyntax.resvalue)
         (scs : list JsSyntax.switchclause),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_7 rv scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_6
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) scs) o
  := @JsPrettyRules.red_stat_switch_default_6.

Definition historical_red_stat_switch_default_7_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_7 rv
            (@nil JsSyntax.switchclause))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_switch_default_7_nil.

Definition historical_red_stat_switch_default_7_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ts : list JsSyntax.stat) (rv : JsSyntax.resvalue)
         (o o1 : JsSyntax.out) (scs : list JsSyntax.switchclause)
         (e : JsSyntax.expr),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_block ts)) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_8 rv o1 scs) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_7 rv
            (@cons JsSyntax.switchclause (JsSyntax.switchclause_intro e ts)
               scs)) o
  := @JsPrettyRules.red_stat_switch_default_7_cons.

Definition historical_red_stat_switch_default_8_normal :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv0 rv rv' : JsSyntax.resvalue) (scs : list JsSyntax.switchclause)
         (o : JsSyntax.out),
       @eq JsSyntax.resvalue rv'
         match
           LibLogic.classicT
             (not (@eq JsSyntax.resvalue rv JsSyntax.resvalue_empty))
           return JsSyntax.resvalue
         with
         | left _ => rv
         | right _ => rv0
         end ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_switch_default_7 rv' scs) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_8 rv0
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) scs) o
  := @JsPrettyRules.red_stat_switch_default_8_normal.

Definition historical_red_stat_switch_default_8_abrupt :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (scs : list JsSyntax.switchclause)
         (rv : JsSyntax.resvalue),
       JsSyntax.abrupt_res R ->
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_switch_default_8 rv (JsSyntax.out_ter S R) scs)
         (JsSyntax.out_ter S (JsCommon.res_overwrite_value_if_empty rv R))
  := @JsPrettyRules.red_stat_switch_default_8_abrupt.

Definition historical_red_stat_label :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (slab : String.string) (t : JsSyntax.stat)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t) o1 ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_label_1 (JsSyntax.label_string slab) o1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_label slab t)) o
  := @JsPrettyRules.red_stat_label.

Definition historical_red_stat_label_1_normal :
       forall (S0 S : JsSyntax.state) (lab : JsSyntax.label)
         (C : JsSyntax.execution_ctx) (R : JsSyntax.res),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_label_1 lab (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_label_1_normal.

Definition historical_red_stat_label_1_break_eq :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (rv : JsSyntax.resvalue)
         (lab : JsSyntax.label),
       @eq JsSyntax.res R (JsSyntax.res_intro JsSyntax.restype_break rv lab) ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_label_1 lab (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_stat_label_1_break_eq.

Definition historical_red_stat_throw :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o : JsSyntax.out)
         (y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_throw_1 y1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_throw e)) o
  := @JsPrettyRules.red_stat_throw.

Definition historical_red_stat_throw_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_throw_1 (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S (JsSyntax.res_throw (JsSyntax.resvalue_value v)))
  := @JsPrettyRules.red_stat_throw_1.

Definition historical_red_stat_try :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (t : JsSyntax.stat) (co : option (prod String.string JsSyntax.stat))
         (fo : option JsSyntax.stat) (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_1 o1 co fo) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic (JsSyntax.stat_try t co fo)) o
  := @JsPrettyRules.red_stat_try.

Definition historical_red_stat_try_1_no_throw :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (co : option (prod String.string JsSyntax.stat))
         (fo : option JsSyntax.stat) (o : JsSyntax.out),
       not
         (@eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw) ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_4 R fo) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_1 (JsSyntax.out_ter S R) co fo) o
  := @JsPrettyRules.red_stat_try_1_no_throw.

Definition historical_red_stat_try_1_throw_no_catch :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (fo : option JsSyntax.stat)
         (o : JsSyntax.out),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_4 R fo) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_1 (JsSyntax.out_ter S R)
            (@None (prod String.string JsSyntax.stat)) fo) o
  := @JsPrettyRules.red_stat_try_1_throw_no_catch.

Definition historical_red_stat_try_1_throw_catch :
       forall (v : JsSyntax.value) (S0 S S' : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (lex : JsSyntax.lexical_env)
         (lex' : list nat) (oldlex : list JsSyntax.env_loc)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (R : JsSyntax.res) (t1 : JsSyntax.stat) (fo : option JsSyntax.stat)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw ->
       @eq JsSyntax.lexical_env lex (JsSyntax.execution_ctx_lexical_env C) ->
       @eq (prod (list nat) JsSyntax.state)
         (@pair (list nat) JsSyntax.state lex' S')
         (JsCommon.lexical_env_alloc_decl S lex) ->
       @eq (list nat) lex' (@cons JsSyntax.env_loc L oldlex) ->
       @eq JsSyntax.resvalue (JsSyntax.res_value R)
         (JsSyntax.resvalue_value v) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding L x
            (@None bool) v JsCommon.throw_irrelevant) o1 ->
       JsPrettyRules.red_stat S' C (JsPrettyInterm.stat_try_2 o1 lex' t1 fo)
         o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_1 (JsSyntax.out_ter S R)
            (@Some (prod JsSyntax.prop_name JsSyntax.stat)
               (@pair JsSyntax.prop_name JsSyntax.stat x t1)) fo) o
  := @JsPrettyRules.red_stat_try_1_throw_catch.

Definition historical_red_stat_try_2_catch :
       forall (C : JsSyntax.execution_ctx) (S0 S : JsSyntax.state)
         (lex' : JsSyntax.lexical_env) (t1 : JsSyntax.stat)
         (fo : option JsSyntax.stat) (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S (JsCommon.execution_ctx_with_lex C lex')
         (JsPrettyInterm.stat_basic t1) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_3 o1 fo) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_2 (JsSyntax.out_void S) lex' t1 fo) o
  := @JsPrettyRules.red_stat_try_2_catch.

Definition historical_red_stat_try_3_catch_result :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (fo : option JsSyntax.stat)
         (o : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_4 R fo) o ->
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_3 (JsSyntax.out_ter S R) fo) o
  := @JsPrettyRules.red_stat_try_3_catch_result.

Definition historical_red_stat_try_4_no_finally :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_try_4 R (@None JsSyntax.stat))
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_try_4_no_finally.

Definition historical_red_stat_try_4_finally :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (t1 : JsSyntax.stat) (o o1 : JsSyntax.out),
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_basic t1) o1 ->
       JsPrettyRules.red_stat S C (JsPrettyInterm.stat_try_5 R o1) o ->
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_try_4 R (@Some JsSyntax.stat t1)) o
  := @JsPrettyRules.red_stat_try_4_finally.

Definition historical_red_stat_try_5_finally_result :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res) (rv : JsSyntax.resvalue),
       JsPrettyRules.red_stat S0 C
         (JsPrettyInterm.stat_try_5 R
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)))
         (JsSyntax.out_ter S R)
  := @JsPrettyRules.red_stat_try_5_finally_result.

Definition historical_red_stat_debugger :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_stat S C
         (JsPrettyInterm.stat_basic JsSyntax.stat_debugger)
         (JsSyntax.out_ter S JsSyntax.res_empty)
  := @JsPrettyRules.red_stat_debugger.

Definition historical_red_expr_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (exte : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       @eq (option JsSyntax.out) (JsPrettyInterm.out_of_ext_expr exte)
         (@Some JsSyntax.out o) ->
       JsPrettyInterm.abort o ->
       not (JsPrettyInterm.abort_intercepted_expr exte) ->
       JsPrettyRules.red_expr S C exte o
  := @JsPrettyRules.red_expr_abort.

Definition historical_red_expr_this :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @eq JsSyntax.value v (JsSyntax.execution_ctx_this_binding C) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic JsSyntax.expr_this)
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_this.

Definition historical_red_expr_identifier :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (y1 : JsSyntax.specret JsSyntax.ref)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_identifier_resolution C x) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_identifier_1 y1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_identifier x)) o
  := @JsPrettyRules.red_expr_identifier.

Definition historical_red_expr_identifier_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_identifier_1 (@JsSyntax.ret JsSyntax.ref S r))
         (JsSyntax.out_ter S (JsSyntax.res_ref r))
  := @JsPrettyRules.red_expr_identifier_1.

Definition historical_red_expr_literal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (i : JsSyntax.literal) (v : JsSyntax.value),
       @eq JsSyntax.value v
         (JsSyntax.value_prim (JsCommon.convert_literal_to_prim i)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_literal i))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_literal.

Definition historical_red_expr_array :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (oes : list (option JsSyntax.expr)) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_array
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_array_0 o1 oes) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_array oes)) o
  := @JsPrettyRules.red_expr_array.

Definition historical_red_expr_array_0 :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oes : list (option JsSyntax.expr))
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_array_1 l oes) o ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_0
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
            oes) o
  := @JsPrettyRules.red_expr_array_0.

Definition historical_red_expr_array_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oes : list (option JsSyntax.expr))
         (o : JsSyntax.out)
         (ElementList Elision : list (option JsSyntax.expr))
         (ElisionLength : nat),
       @eq (list (option JsSyntax.expr)) oes
         (@LibList.append (option JsSyntax.expr) ElementList Elision) ->
       or
         (@eq (list (option JsSyntax.expr)) ElementList
            (@nil (option JsSyntax.expr)))
         (@ex JsSyntax.expr
            (fun e : JsSyntax.expr =>
             @ex (list (option JsSyntax.expr))
               (fun oes' : list (option JsSyntax.expr) =>
                @eq (list (option JsSyntax.expr)) ElementList
                  (@LibList.append (option JsSyntax.expr) oes'
                     (@cons (option JsSyntax.expr)
                        (@Some JsSyntax.expr e) (@nil (option JsSyntax.expr))))))) ->
       @LibList.Forall (option JsSyntax.expr)
         (fun y : option JsSyntax.expr =>
          @eq (option JsSyntax.expr) y (@None JsSyntax.expr)) Elision ->
       @eq nat ElisionLength (@LibList.length (option JsSyntax.expr) Elision) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_2 l ElementList
            (LibInt.my_Z_of_nat ElisionLength)) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_array_1 l oes) o
  := @JsPrettyRules.red_expr_array_1.

Definition historical_red_expr_array_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (elst : list (option JsSyntax.expr))
         (elgth : BinNums.Z) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3 l elst BinNums.Z0) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length l elgth o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_array_2 l elst elgth)
         o
  := @JsPrettyRules.red_expr_array_2.

Definition historical_red_expr_array_3_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (firstIndex : BinNums.Z),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3 l (@nil (option JsSyntax.expr))
            firstIndex)
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_expr_array_3_nil.

Definition historical_red_expr_array_3_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oes : list (option JsSyntax.expr))
         (o : JsSyntax.out)
         (Elision ElementList : list (option JsSyntax.expr))
         (ElisionLength : nat) (firstIndex : BinNums.Z),
       @eq (list (option JsSyntax.expr))
         (@cons (option JsSyntax.expr) (@None JsSyntax.expr) oes)
         (@LibList.append (option JsSyntax.expr) Elision ElementList) ->
       or
         (@eq (list (option JsSyntax.expr)) ElementList
            (@nil (option JsSyntax.expr)))
         (@ex JsSyntax.expr
            (fun e : JsSyntax.expr =>
             @ex (list (option JsSyntax.expr))
               (fun oes' : list (option JsSyntax.expr) =>
                @eq (list (option JsSyntax.expr)) ElementList
                  (@cons (option JsSyntax.expr) (@Some JsSyntax.expr e) oes')))) ->
       @LibList.Forall (option JsSyntax.expr)
         (fun y : option JsSyntax.expr =>
          @eq (option JsSyntax.expr) y (@None JsSyntax.expr)) Elision ->
       @eq nat ElisionLength (@LibList.length (option JsSyntax.expr) Elision) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3 l ElementList
            (LibInt.my_Z_of_nat ElisionLength)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3 l
            (@cons (option JsSyntax.expr) (@None JsSyntax.expr) oes)
            firstIndex) o
  := @JsPrettyRules.red_expr_array_3_none.

Definition historical_red_expr_array_3_some_val :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (y : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out) (oes : list (option JsSyntax.expr))
         (e : JsSyntax.expr) (firstIndex : BinNums.Z),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_1 l y oes firstIndex) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3 l
            (@cons (option JsSyntax.expr) (@Some JsSyntax.expr e) oes)
            firstIndex) o
  := @JsPrettyRules.red_expr_array_3_some_val.

Definition historical_red_expr_array_3_get_len :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (o1 o : JsSyntax.out) (oes : list (option JsSyntax.expr))
         (firstIndex : BinNums.Z),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_3_2 l v o1 oes firstIndex) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_1 l (@JsSyntax.ret JsSyntax.value S' v)
            oes firstIndex) o
  := @JsPrettyRules.red_expr_array_3_get_len.

Definition historical_red_expr_array_3_convert_len :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen v : JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z) (oes : list (option JsSyntax.expr))
         (firstIndex : BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S' C
         (JsPrettyInterm.spec_to_uint32 vlen) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_3_3 l v y oes firstIndex) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_2 l v
            (JsSyntax.out_ter S' (JsSyntax.res_val vlen)) oes firstIndex) o
  := @JsPrettyRules.red_expr_array_3_convert_len.

Definition historical_red_expr_array_3_add_len :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (lenuint32 : BinNums.Z) (oes : list (option JsSyntax.expr))
         (firstIndex : BinNums.Z) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number
                  (JsNumber.of_int (BinInt.Z.add lenuint32 firstIndex))))) o1 ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.expr_array_3_4 l v o1 oes)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_3 l v
            (@JsSyntax.ret BinNums.Z S' lenuint32) oes firstIndex) o
  := @JsPrettyRules.red_expr_array_3_add_len.

Definition historical_red_expr_array_3_def_own_prop :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (s : String.string) (oes : list (option JsSyntax.expr))
         (o1 o : JsSyntax.out) (Desc : JsSyntax.descriptor),
       @eq JsSyntax.descriptor Desc
         (JsCommon.descriptor_intro_data v true true true) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l s Desc false) o1 ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.expr_array_3_5 l o1 oes) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_4 l v
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))) oes) o
  := @JsPrettyRules.red_expr_array_3_def_own_prop.

Definition historical_red_expr_array_3_next :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oes : list (option JsSyntax.expr)),
       JsSyntax.out ->
       forall (o : JsSyntax.out) (b : bool),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_3 l oes BinNums.Z0) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_3_5 l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
            oes) o
  := @JsPrettyRules.red_expr_array_3_next.

Definition historical_red_expr_array_add_length :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out)
         (elgth : BinNums.Z),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_0 l elgth) o ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_add_length l elgth
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_expr_array_add_length.

Definition historical_red_expr_array_add_length_0 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o1 o : JsSyntax.out)
         (elgth : BinNums.Z),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_1 l elgth o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_0 l elgth) o
  := @JsPrettyRules.red_expr_array_add_length_0.

Definition historical_red_expr_array_add_length_1 :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen : JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z) (o : JsSyntax.out)
         (elgth : BinNums.Z),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 vlen) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_2 l y elgth) o ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_add_length_1 l elgth
            (JsSyntax.out_ter S (JsSyntax.res_val vlen))) o
  := @JsPrettyRules.red_expr_array_add_length_1.

Definition historical_red_expr_array_add_length_2 :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (y : JsSyntax.specret BinNums.Z)
         (lenuint32 : BinNums.Z) (o : JsSyntax.out)
         (elgth : BinNums.Z),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32
            (JsSyntax.value_prim
               (JsSyntax.prim_number
                  (JsNumber.of_int (BinInt.Z.add lenuint32 elgth))))) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_3 l y) o ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_add_length_2 l
            (@JsSyntax.ret BinNums.Z S lenuint32) elgth) o
  := @JsPrettyRules.red_expr_array_add_length_2.

Definition historical_red_expr_array_add_length_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen : BinNums.Z)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int vlen)))
            JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_array_add_length_4 l o1) o ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_add_length_3 l
            (@JsSyntax.ret BinNums.Z S vlen)) o
  := @JsPrettyRules.red_expr_array_add_length_3.

Definition historical_red_expr_array_add_length_4 :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (R : JsSyntax.res),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_array_add_length_4 l (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_expr_array_add_length_4.

Definition historical_red_expr_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (pds : JsSyntax.propdefs) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_0 o1 pds) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_object pds)) o
  := @JsPrettyRules.red_expr_object.

Definition historical_red_expr_object_0 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (pds : JsSyntax.propdefs)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_1 l pds) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_object_0
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
            pds) o
  := @JsPrettyRules.red_expr_object_0.

Definition historical_red_expr_object_1_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_1 l
            (@nil (prod JsSyntax.propname JsSyntax.propbody)))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_expr_object_1_nil.

Definition historical_red_expr_object_1_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (l : JsSyntax.object_loc)
         (pn : JsSyntax.propname) (pb : JsSyntax.propbody)
         (pds : JsSyntax.propdefs) (o : JsSyntax.out),
       @eq JsSyntax.prop_name x (JsPreliminary.string_of_propname pn) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_2 l x pb pds) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_1 l
            (@cons (prod JsSyntax.propname JsSyntax.propbody)
               (@pair JsSyntax.propname JsSyntax.propbody pn pb) pds)) o
  := @JsPrettyRules.red_expr_object_1_cons.

Definition historical_red_expr_object_2_val :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (pds : JsSyntax.propdefs)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_3_val l x y1 pds) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_2 l x (JsSyntax.propbody_val e) pds) o
  := @JsPrettyRules.red_expr_object_2_val.

Definition historical_red_expr_object_3_val :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (v : JsSyntax.value)
         (o : JsSyntax.out) (pds : JsSyntax.propdefs),
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro v true true true)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_4 l x
            (JsCommon.descriptor_of_attributes A) pds) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_object_3_val l x
            (@JsSyntax.ret JsSyntax.value S v) pds) o
  := @JsPrettyRules.red_expr_object_3_val.

Definition historical_red_expr_object_2_get :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bd : JsSyntax.funcbody) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (o o1 : JsSyntax.out)
         (pds : JsSyntax.propdefs),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_new_function_in C
            (@nil String.string) bd) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_3_get l x o1 pds) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_2 l x (JsSyntax.propbody_get bd) pds) o
  := @JsPrettyRules.red_expr_object_2_get.

Definition historical_red_expr_object_3_get :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Desc : JsSyntax.descriptor) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (pds : JsSyntax.propdefs) (o : JsSyntax.out),
       @eq JsSyntax.descriptor Desc
         (JsSyntax.descriptor_intro (@None JsSyntax.value)
            (@None bool) (@Some JsSyntax.value v) (@None JsSyntax.value)
            (@Some bool true) (@Some bool true)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_4 l x Desc pds)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_object_3_get l x
            (JsSyntax.out_ter S (JsSyntax.res_val v)) pds) o
  := @JsPrettyRules.red_expr_object_3_get.

Definition historical_red_expr_object_2_set :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (pds : JsSyntax.propdefs) (o o1 : JsSyntax.out)
         (bd : JsSyntax.funcbody) (args : list String.string),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_new_function_in C args bd) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_3_set l x o1 pds) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_object_2 l x (JsSyntax.propbody_set args bd)
            pds) o
  := @JsPrettyRules.red_expr_object_2_set.

Definition historical_red_expr_object_3_set :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Desc : JsSyntax.descriptor) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (pds : JsSyntax.propdefs) (o : JsSyntax.out),
       @eq JsSyntax.descriptor Desc
         (JsSyntax.descriptor_intro (@None JsSyntax.value)
            (@None bool) (@None JsSyntax.value) (@Some JsSyntax.value v)
            (@Some bool true) (@Some bool true)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_4 l x Desc pds)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_object_3_set l x
            (JsSyntax.out_ter S (JsSyntax.res_val v)) pds) o
  := @JsPrettyRules.red_expr_object_3_set.

Definition historical_red_expr_object_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Desc : JsSyntax.descriptor) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (pds : JsSyntax.propdefs)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x Desc false) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_5 l pds o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_4 l x Desc pds)
         o
  := @JsPrettyRules.red_expr_object_4.

Definition historical_red_expr_object_5 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (l : JsSyntax.object_loc)
         (pds : JsSyntax.propdefs) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_object_1 l pds) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_object_5 l pds
            (JsSyntax.out_ter S (JsSyntax.res_normal rv))) o
  := @JsPrettyRules.red_expr_object_5.

Definition historical_red_expr_member :
       forall (x : JsSyntax.prop_name) (S0 : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (e1 : JsSyntax.expr)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_basic
            (JsSyntax.expr_access e1
               (JsSyntax.expr_literal (JsSyntax.literal_string x)))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_member e1 x)) o
  := @JsPrettyRules.red_expr_member.

Definition historical_red_expr_access :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 e2 : JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_access_1 y1 e2) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_access e1 e2)) o
  := @JsPrettyRules.red_expr_access.

Definition historical_red_expr_access_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e2) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_access_2 v1 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_access_1 (@JsSyntax.ret JsSyntax.value S v1) e2)
         o
  := @JsPrettyRules.red_expr_access_1.

Definition historical_red_expr_access_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_check_object_coercible v1) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_access_3 v1 o1 v2) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_access_2 v1 (@JsSyntax.ret JsSyntax.value S v2))
         o
  := @JsPrettyRules.red_expr_access_2.

Definition historical_red_expr_access_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v2) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_access_4 v1 o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_access_3 v1 (JsSyntax.out_void S) v2) o
  := @JsPrettyRules.red_expr_access_3.

Definition historical_red_expr_access_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (x : JsSyntax.prop_name)
         (r : JsSyntax.ref),
       @eq JsSyntax.ref r
         (JsCommon.ref_create_value v1 x (JsSyntax.execution_ctx_strict C)) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_access_4 v1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x)))))
         (JsSyntax.out_ter S (JsSyntax.res_ref r))
  := @JsPrettyRules.red_expr_access_4.

Definition historical_red_expr_new :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 : JsSyntax.expr) (e2s : list JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_new_1 y1 e2s) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_new e1 e2s)) o
  := @JsPrettyRules.red_expr_new.

Definition historical_red_expr_new_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e2s : list JsSyntax.expr) (v : JsSyntax.value)
         (y1 : JsSyntax.specret (list JsSyntax.value))
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr e2s) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_new_2 v y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_new_1 (@JsSyntax.ret JsSyntax.value S v) e2s) o
  := @JsPrettyRules.red_expr_new_1.

Definition historical_red_expr_new_2_type_error_not_object :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (v : JsSyntax.value) (vs : list JsSyntax.value),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_new_2 v
            (@JsSyntax.ret (list JsSyntax.value) S vs)) o
  := @JsPrettyRules.red_expr_new_2_type_error_not_object.

Definition historical_red_expr_new_2_type_error_no_construct :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (l : JsSyntax.object_loc)
         (vs : list JsSyntax.value),
       @JsCommon.object_method (option JsSyntax.construct)
         JsSyntax.object_construct_ S l (@None JsSyntax.construct) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_new_2 (JsSyntax.value_object l)
            (@JsSyntax.ret (list JsSyntax.value) S vs)) o
  := @JsPrettyRules.red_expr_new_2_type_error_no_construct.

Definition historical_red_expr_new_2_construct :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vs : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct l vs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_new_2 (JsSyntax.value_object l)
            (@JsSyntax.ret (list JsSyntax.value) S vs)) o
  := @JsPrettyRules.red_expr_new_2_construct.

Definition historical_red_expr_call :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 : JsSyntax.expr) (e2s : list JsSyntax.expr)
         (o1 o2 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e1) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_1 o1 (JsCommon.is_syntactic_eval e1) e2s)
         o2 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_call e1 e2s)) o2
  := @JsPrettyRules.red_expr_call.

Definition historical_red_expr_call_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (is_eval_direct : bool)
         (e2s : list JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value rv) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_2 (JsSyntax.res_normal rv) is_eval_direct
            e2s y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)) is_eval_direct e2s)
         o
  := @JsPrettyRules.red_expr_call_1.

Definition historical_red_expr_call_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (v : JsSyntax.value)
         (e2s : list JsSyntax.expr) (is_eval_direct : bool)
         (y1 : JsSyntax.specret (list JsSyntax.value))
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr e2s) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_3 (JsSyntax.res_normal rv) v
            is_eval_direct y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_2 (JsSyntax.res_normal rv) is_eval_direct
            e2s (@JsSyntax.ret JsSyntax.value S v)) o
  := @JsPrettyRules.red_expr_call_2.

Definition historical_red_expr_call_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (rv : JsSyntax.resvalue)
         (v : JsSyntax.value) (is_eval_direct : bool)
         (vs : list JsSyntax.value),
       or (not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object))
         (@ex JsSyntax.object_loc
            (fun l : JsSyntax.object_loc =>
             and (@eq JsSyntax.value v (JsSyntax.value_object l))
               (not (JsCommon.is_callable S (JsSyntax.value_object l))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_3 (JsSyntax.res_normal rv) v
            is_eval_direct (@JsSyntax.ret (list JsSyntax.value) S vs)) o
  := @JsPrettyRules.red_expr_call_3.

Definition historical_red_expr_call_3_callable :
       forall (l : JsSyntax.object_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (o : JsSyntax.out)
         (rv : JsSyntax.resvalue) (is_eval_direct : bool)
         (vs : list JsSyntax.value),
       JsCommon.is_callable S (JsSyntax.value_object l) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_4 (JsSyntax.res_normal rv) l
            is_eval_direct vs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_3 (JsSyntax.res_normal rv)
            (JsSyntax.value_object l) is_eval_direct
            (@JsSyntax.ret (list JsSyntax.value) S vs)) o
  := @JsPrettyRules.red_expr_call_3_callable.

Definition historical_red_expr_call_4_prop :
       forall (v : JsSyntax.value) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (o : JsSyntax.out)
         (r : JsSyntax.ref) (l : JsSyntax.object_loc)
         (is_eval_direct : bool) (vs : list JsSyntax.value),
       JsCommon.ref_is_property r ->
       JsCommon.ref_is_value r v ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_5 l is_eval_direct vs
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_4
            (JsSyntax.res_normal (JsSyntax.resvalue_ref r)) l is_eval_direct
            vs) o
  := @JsPrettyRules.red_expr_call_4_prop.

Definition historical_red_expr_call_4_env :
       forall (L : JsSyntax.env_loc) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (r : JsSyntax.ref) (l : JsSyntax.object_loc)
         (is_eval_direct : bool) (vs : list JsSyntax.value),
       JsCommon.ref_is_env_record r L ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_implicit_this_value L) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_5 l is_eval_direct vs o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_4
            (JsSyntax.res_normal (JsSyntax.resvalue_ref r)) l is_eval_direct
            vs) o
  := @JsPrettyRules.red_expr_call_4_env.

Definition historical_red_expr_call_4_not_ref :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (l : JsSyntax.object_loc)
         (is_eval_direct : bool) (vs : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_5 l is_eval_direct vs
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef))))
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_call_4
            (JsSyntax.res_normal (JsSyntax.resvalue_value v)) l
            is_eval_direct vs) o
  := @JsPrettyRules.red_expr_call_4_not_ref.

Definition historical_red_expr_call_5_eval :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (is_eval_direct : bool) (vs : list JsSyntax.value)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval is_eval_direct vs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_5
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global_eval)
            is_eval_direct vs (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_expr_call_5_eval.

Definition historical_red_expr_call_5_not_eval :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (is_eval_direct : bool)
         (vs : list JsSyntax.value) (v : JsSyntax.value)
         (o : JsSyntax.out),
       not
         (@eq JsSyntax.object_loc l
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global_eval)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call l v vs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_call_5 l is_eval_direct vs
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_expr_call_5_not_eval.

Definition historical_red_expr_function_unnamed :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list String.string) (bd : JsSyntax.funcbody)
         (lex : JsSyntax.lexical_env) (o : JsSyntax.out),
       @eq JsSyntax.lexical_env lex (JsSyntax.execution_ctx_lexical_env C) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object args bd lex
            (JsSyntaxAux.funcbody_is_strict bd)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic
            (JsSyntax.expr_function (@None String.string) args bd)) o
  := @JsPrettyRules.red_expr_function_unnamed.

Definition historical_red_expr_function_named :
       forall (lex' : list nat) (S' : JsSyntax.state)
         (L : JsSyntax.env_loc) (lextail : list JsSyntax.env_loc)
         (E : JsSyntax.env_record) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string) (args : list String.string)
         (bd : JsSyntax.funcbody) (o : JsSyntax.out),
       @eq (prod (list nat) JsSyntax.state)
         (@pair (list nat) JsSyntax.state lex' S')
         (JsCommon.lexical_env_alloc_decl S
            (JsSyntax.execution_ctx_lexical_env C)) ->
       @eq (list nat) lex' (@cons JsSyntax.env_loc L lextail) ->
       JsCommon.env_record_binds S' L E ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_env_record_create_immutable_binding L s) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.expr_function_1 s args bd L lex' o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic
            (JsSyntax.expr_function (@Some String.string s) args bd)) o
  := @JsPrettyRules.red_expr_function_named.

Definition historical_red_expr_function_named_1 :
       forall (o1 : JsSyntax.out) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (s : String.string)
         (args : list String.string) (bd : JsSyntax.funcbody)
         (L : JsSyntax.env_loc) (scope : JsSyntax.lexical_env)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object args bd scope
            (JsSyntaxAux.funcbody_is_strict bd)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_function_2 s L o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_function_1 s args bd L scope
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_expr_function_named_1.

Definition historical_red_expr_function_named_2 :
       forall (o1 : JsSyntax.out) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (s : String.string)
         (L : JsSyntax.env_loc) (l : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_initialize_immutable_binding L s
            (JsSyntax.value_object l)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_function_3 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_function_2 s L
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_expr_function_named_2.

Definition historical_red_expr_function_named_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_function_3 l (JsSyntax.out_void S))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_expr_function_named_3.

Definition historical_red_expr_prepost :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.unary_op) (e : JsSyntax.expr)
         (o1 o : JsSyntax.out),
       JsCommon.prepost_unary_op op ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_prepost_1 op o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_unary_op op e)) o
  := @JsPrettyRules.red_expr_prepost.

Definition historical_red_expr_prepost_1_valid :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.unary_op)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value rv) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_prepost_2 op (JsSyntax.res_normal rv) y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_prepost_1 op
            (JsSyntax.out_ter S (JsSyntax.res_normal rv))) o
  := @JsPrettyRules.red_expr_prepost_1_valid.

Definition historical_red_expr_prepost_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.unary_op)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_prepost_3 op (JsSyntax.res_normal rv) o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_prepost_2 op (JsSyntax.res_normal rv)
            (@JsSyntax.ret JsSyntax.value S v)) o
  := @JsPrettyRules.red_expr_prepost_2.

Definition historical_red_expr_prepost_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.unary_op)
         (number_op : JsNumber.number -> JsNumber.number)
         (is_pre : bool) (v : JsSyntax.value) (n1 n2 : JsNumber.number)
         (o1 o : JsSyntax.out),
       JsCommon.prepost_op op number_op is_pre ->
       @eq JsNumber.number n2 (number_op n1) ->
       @eq JsSyntax.value v
         (JsSyntax.value_prim
            (JsSyntax.prim_number
               match (is_pre : bool) return JsNumber.number with
               | true => n2
               | false => n1
               end)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value rv
            (JsSyntax.value_prim (JsSyntax.prim_number n2))) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_prepost_4 v o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_prepost_3 op (JsSyntax.res_normal rv)
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n1))))) o
  := @JsPrettyRules.red_expr_prepost_3.

Definition historical_red_expr_prepost_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_prepost_4 v (JsSyntax.out_void S))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_prepost_4.

Definition historical_red_expr_unary_op :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.unary_op) (e : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       JsCommon.regular_unary_op op ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_unary_op_1 op y1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_unary_op op e)) o
  := @JsPrettyRules.red_expr_unary_op.

Definition historical_red_expr_unary_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.unary_op) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_unary_op_2 op v) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_unary_op_1 op
            (@JsSyntax.ret JsSyntax.value S v)) o
  := @JsPrettyRules.red_expr_unary_op_1.

Definition historical_red_expr_delete :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic
            (JsSyntax.expr_unary_op JsSyntax.unary_op_delete e)) o
  := @JsPrettyRules.red_expr_delete.

Definition historical_red_expr_delete_1_not_ref :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       not (JsCommon.resvalue_is_ref rv) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_delete_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_expr_delete_1_not_ref.

Definition historical_red_expr_delete_1_ref_unresolvable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (o : JsSyntax.out),
       JsCommon.ref_is_unresolvable r ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_2 r) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_delete_1
            (JsSyntax.out_ter S (JsSyntax.res_ref r))) o
  := @JsPrettyRules.red_expr_delete_1_ref_unresolvable.

Definition historical_red_expr_delete_2_strict :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (o : JsSyntax.out),
       @eq bool (JsSyntax.ref_strict r) true ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_syntax) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_2 r) o
  := @JsPrettyRules.red_expr_delete_2_strict.

Definition historical_red_expr_delete_2_not_strict :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref),
       @eq bool (JsSyntax.ref_strict r) false ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_2 r)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_expr_delete_2_not_strict.

Definition historical_red_expr_delete_1_ref_property :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (v : JsSyntax.value) (o1 o : JsSyntax.out),
       JsCommon.ref_is_property r ->
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_value v) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_3 r o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_delete_1
            (JsSyntax.out_ter S (JsSyntax.res_ref r))) o
  := @JsPrettyRules.red_expr_delete_1_ref_property.

Definition historical_red_expr_delete_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (l : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete l (JsSyntax.ref_name r)
            (JsSyntax.ref_strict r)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_delete_3 r
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_expr_delete_3.

Definition historical_red_expr_delete_1_ref_env_record :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       JsCommon.ref_is_env_record r L ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_4 r L) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_delete_1
            (JsSyntax.out_ter S (JsSyntax.res_ref r))) o
  := @JsPrettyRules.red_expr_delete_1_ref_env_record.

Definition historical_red_expr_delete_4_strict :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       @eq bool (JsSyntax.ref_strict r) true ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_syntax) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_4 r L) o
  := @JsPrettyRules.red_expr_delete_4_strict.

Definition historical_red_expr_delete_4_not_strict :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       @eq bool (JsSyntax.ref_strict r) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding L
            (JsSyntax.ref_name r)) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_delete_4 r L) o
  := @JsPrettyRules.red_expr_delete_4_not_strict.

Definition historical_red_expr_unary_op_void :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_2 JsSyntax.unary_op_void v)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_expr_unary_op_void.

Definition historical_red_expr_typeof :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_typeof_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic
            (JsSyntax.expr_unary_op JsSyntax.unary_op_typeof e)) o
  := @JsPrettyRules.red_expr_typeof.

Definition historical_red_expr_typeof_1_value :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_typeof_2 (@JsSyntax.ret JsSyntax.value S v)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_typeof_1
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_expr_typeof_1_value.

Definition historical_red_expr_typeof_1_ref_unresolvable :
       forall (S0 S : JsSyntax.state) (r : JsSyntax.ref)
         (C : JsSyntax.execution_ctx),
       JsCommon.ref_is_unresolvable r ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_typeof_1
            (JsSyntax.out_ter S (JsSyntax.res_ref r)))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim
                  (JsSyntax.prim_string
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii false true true false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false false true
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false true true true
                                             false true true false)
                                          (String.String
                                             (Ascii.Ascii true false true
                                                false false true true false)
                                             (String.String
                                                (Ascii.Ascii false false true
                                                  false false true true false)
                                                String.EmptyString)))))))))))))
  := @JsPrettyRules.red_expr_typeof_1_ref_unresolvable.

Definition historical_red_expr_typeof_1_ref_resolvable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       not (JsCommon.ref_is_unresolvable r) ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_ref r)) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_typeof_2 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_typeof_1
            (JsSyntax.out_ter S (JsSyntax.res_ref r))) o
  := @JsPrettyRules.red_expr_typeof_1_ref_resolvable.

Definition historical_red_expr_typeof_2 :
       forall (S0 S : JsSyntax.state) (s : String.string)
         (C : JsSyntax.execution_ctx) (v : JsSyntax.value),
       @eq String.string s (JsPreliminary.typeof_value S v) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_typeof_2 (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_expr_typeof_2.

Definition historical_red_expr_unary_op_add :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_2 JsSyntax.unary_op_add v) o
  := @JsPrettyRules.red_expr_unary_op_add.

Definition historical_red_expr_unary_op_neg :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_unary_op_neg_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_2 JsSyntax.unary_op_neg v) o
  := @JsPrettyRules.red_expr_unary_op_neg.

Definition historical_red_expr_unary_op_neg_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (n : JsNumber.number),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_unary_op_neg_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_number (JsNumber.neg n)))))
  := @JsPrettyRules.red_expr_unary_op_neg_1.

Definition historical_red_expr_unary_op_bitwise_not :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (y1 : JsSyntax.specret BinNums.Z)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C (JsPrettyInterm.spec_to_int32 v)
         y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_bitwise_not_1 y1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_2 JsSyntax.unary_op_bitwise_not v) o
  := @JsPrettyRules.red_expr_unary_op_bitwise_not.

Definition historical_red_expr_unary_op_bitwise_not_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (k : BinNums.Z) (n : JsNumber.number),
       @eq JsNumber.number n (JsNumber.of_int (JsNumber.int32_bitwise_not k)) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_unary_op_bitwise_not_1
            (@JsSyntax.ret BinNums.Z S k))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_expr_unary_op_bitwise_not_1.

Definition historical_red_expr_unary_op_not :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_boolean v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_unary_op_not_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_unary_op_2 JsSyntax.unary_op_not v) o
  := @JsPrettyRules.red_expr_unary_op_not.

Definition historical_red_expr_unary_op_not_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_unary_op_not_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool (LibBool.neg b)))))
  := @JsPrettyRules.red_expr_unary_op_not_1.

Definition historical_red_expr_binary_op :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op) (e1 e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       JsCommon.regular_binary_op op ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_1 op y1 e2)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_binary_op e1 op e2)) o
  := @JsPrettyRules.red_expr_binary_op.

Definition historical_red_expr_binary_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op) (v1 : JsSyntax.value)
         (e2 : JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e2) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_2 op v1 y1)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_1 op
            (@JsSyntax.ret JsSyntax.value S v1) e2) o
  := @JsPrettyRules.red_expr_binary_op_1.

Definition historical_red_expr_binary_op_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op) (v1 v2 : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_2 op v1
            (@JsSyntax.ret JsSyntax.value S v2)) o
  := @JsPrettyRules.red_expr_binary_op_2.

Definition historical_red_expr_binary_op_add :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value)
         (y1 : JsSyntax.specret (prod JsSyntax.value JsSyntax.value))
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice
            (JsPrettyInterm.spec_to_primitive_auto v1)
            (JsPrettyInterm.spec_to_primitive_auto v2)) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_add_1 y1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_add v1 v2) o
  := @JsPrettyRules.red_expr_binary_op_add.

Definition historical_red_expr_binary_op_add_1_string :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value)
         (y1 : JsSyntax.specret (prod JsSyntax.value JsSyntax.value))
         (o : JsSyntax.out),
       or (@eq JsSyntax.type (JsCommon.type_of v1) JsSyntax.type_string)
         (@eq JsSyntax.type (JsCommon.type_of v2) JsSyntax.type_string) ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice
            (JsPrettyInterm.spec_to_string v1)
            (JsPrettyInterm.spec_to_string v2)) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_add_string_1 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_add_1
            (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
               (@pair JsSyntax.value JsSyntax.value v1 v2))) o
  := @JsPrettyRules.red_expr_binary_op_add_1_string.

Definition historical_red_expr_binary_op_add_string_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s1 s2 s : String.string),
       @eq String.string s (String.append s1 s2) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_add_string_1
            (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
               (@pair JsSyntax.value JsSyntax.value
                  (JsSyntax.value_prim (JsSyntax.prim_string s1))
                  (JsSyntax.value_prim (JsSyntax.prim_string s2)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_expr_binary_op_add_string_1.

Definition historical_red_expr_binary_op_add_1_number :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value)
         (y1 : JsSyntax.specret (prod JsSyntax.value JsSyntax.value))
         (o : JsSyntax.out),
       not
         (or (@eq JsSyntax.type (JsCommon.type_of v1) JsSyntax.type_string)
            (@eq JsSyntax.type (JsCommon.type_of v2) JsSyntax.type_string)) ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice
            (JsPrettyInterm.spec_to_number v1)
            (JsPrettyInterm.spec_to_number v2)) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_puremath_op_1 JsNumber.add y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_add_1
            (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
               (@pair JsSyntax.value JsSyntax.value v1 v2))) o
  := @JsPrettyRules.red_expr_binary_op_add_1_number.

Definition historical_red_expr_puremath_op :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op)
         (F : JsNumber.number -> JsNumber.number -> JsNumber.number)
         (v1 v2 : JsSyntax.value)
         (y1 : JsSyntax.specret (prod JsSyntax.value JsSyntax.value))
         (o : JsSyntax.out),
       JsCommon.puremath_op op F ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice
            (JsPrettyInterm.spec_to_number v1)
            (JsPrettyInterm.spec_to_number v2)) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_puremath_op_1 F y1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o
  := @JsPrettyRules.red_expr_puremath_op.

Definition historical_red_expr_puremath_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (F : JsNumber.number -> JsNumber.number -> JsNumber.number)
         (n n1 n2 : JsNumber.number),
       @eq JsNumber.number n (F n1 n2) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_puremath_op_1 F
            (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
               (@pair JsSyntax.value JsSyntax.value
                  (JsSyntax.value_prim (JsSyntax.prim_number n1))
                  (JsSyntax.value_prim (JsSyntax.prim_number n2)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_expr_puremath_op_1.

Definition historical_red_expr_shift_op :
       forall (b_unsigned : bool) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (op : JsSyntax.binary_op)
         (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (ext : JsSyntax.value -> JsPrettyInterm.ext_spec)
         (v1 v2 : JsSyntax.value) (y1 : JsSyntax.specret BinNums.Z)
         (o : JsSyntax.out),
       JsCommon.shift_op op b_unsigned F ->
       @eq (JsSyntax.value -> JsPrettyInterm.ext_spec) ext
         match
           (b_unsigned : bool) return (JsSyntax.value -> JsPrettyInterm.ext_spec)
         with
         | true => JsPrettyInterm.spec_to_uint32
         | false => JsPrettyInterm.spec_to_int32
         end ->
       @JsPrettyRules.red_spec BinNums.Z S C (ext v1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_shift_op_1 F y1 v2) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o
  := @JsPrettyRules.red_expr_shift_op.

Definition historical_red_expr_shift_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (k1 : BinNums.Z) (v2 : JsSyntax.value)
         (y1 : JsSyntax.specret BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 v2) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_shift_op_2 F k1 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_shift_op_1 F (@JsSyntax.ret BinNums.Z S k1) v2)
         o
  := @JsPrettyRules.red_expr_shift_op_1.

Definition historical_red_expr_shift_op_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (k1 k2 : BinNums.Z) (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (n : JsNumber.number),
       @eq JsNumber.number n (JsNumber.of_int (F k1 (JsNumber.modulo_32 k2))) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_shift_op_2 F k1 (@JsSyntax.ret BinNums.Z S k2))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_expr_shift_op_2.

Definition historical_red_expr_inequality_op :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (op : JsSyntax.binary_op)
         (b_swap b_neg : bool) (o : JsSyntax.out),
       JsCommon.inequality_op op b_swap b_neg ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_inequality_op_1 b_swap b_neg v1 v2) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o
  := @JsPrettyRules.red_expr_inequality_op.

Definition historical_red_expr_inequality_op_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (b_swap b_neg : bool)
         (y1 : JsSyntax.specret (prod JsSyntax.value JsSyntax.value))
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice
            (JsPrettyInterm.spec_to_primitive_auto v1)
            (JsPrettyInterm.spec_to_primitive_auto v2)) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_inequality_op_2 b_swap b_neg y1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_inequality_op_1 b_swap b_neg v1 v2) o
  := @JsPrettyRules.red_expr_inequality_op_1.

Definition historical_red_expr_inequality_op_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w1 w2 wa wb wr wr' : JsSyntax.prim) (b_swap b_neg : bool),
       @eq (prod JsSyntax.prim JsSyntax.prim)
         (@pair JsSyntax.prim JsSyntax.prim wa wb)
         match (b_swap : bool) return (prod JsSyntax.prim JsSyntax.prim) with
         | true => @pair JsSyntax.prim JsSyntax.prim w2 w1
         | false => @pair JsSyntax.prim JsSyntax.prim w1 w2
         end ->
       @eq JsSyntax.prim wr (JsPreliminary.inequality_test_primitive wa wb) ->
       @eq JsSyntax.prim wr'
         match
           LibLogic.classicT (@eq JsSyntax.prim wr JsSyntax.prim_undef)
           return JsSyntax.prim
         with
         | left _ => JsSyntax.prim_bool false
         | right _ =>
             match
               LibLogic.classicT
                 (and (@eq bool b_neg true)
                    (@eq JsSyntax.prim wr (JsSyntax.prim_bool true)))
               return JsSyntax.prim
             with
             | left _ => JsSyntax.prim_bool false
             | right _ =>
                 match
                   LibLogic.classicT
                     (and (@eq bool b_neg true)
                        (@eq JsSyntax.prim wr (JsSyntax.prim_bool false)))
                   return JsSyntax.prim
                 with
                 | left _ => JsSyntax.prim_bool true
                 | right _ => wr
                 end
             end
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_inequality_op_2 b_swap b_neg
            (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
               (@pair JsSyntax.value JsSyntax.value
                  (JsSyntax.value_prim w1) (JsSyntax.value_prim w2))))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim wr')))
  := @JsPrettyRules.red_expr_inequality_op_2.

Definition historical_red_expr_binary_op_instanceof_non_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v2) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_instanceof v1 v2)
         o
  := @JsPrettyRules.red_expr_binary_op_instanceof_non_object.

Definition historical_red_expr_binary_op_instanceof_non_instance :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (l : JsSyntax.object_loc)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.builtin_has_instance)
         JsSyntax.object_has_instance_ S l
         (@None JsSyntax.builtin_has_instance) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_instanceof v1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_expr_binary_op_instanceof_non_instance.

Definition historical_red_expr_binary_op_instanceof_normal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (l : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance l v1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_instanceof v1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_expr_binary_op_instanceof_normal.

Definition historical_red_expr_binary_op_in_non_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v2) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_in v1 v2) o
  := @JsPrettyRules.red_expr_binary_op_in_non_object.

Definition historical_red_expr_binary_op_in_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (l : JsSyntax.object_loc)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v1) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_in_1 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_in v1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_expr_binary_op_in_object.

Definition historical_red_expr_binary_op_in_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop l x) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_in_1 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x))))) o
  := @JsPrettyRules.red_expr_binary_op_in_1.

Definition historical_red_expr_binary_op_equal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal v1 v2) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_equal v1 v2) o
  := @JsPrettyRules.red_expr_binary_op_equal.

Definition historical_red_expr_binary_op_disequal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal v1 v2) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_disequal_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_disequal v1 v2)
         o
  := @JsPrettyRules.red_expr_binary_op_disequal.

Definition historical_red_expr_binary_op_disequal_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_binary_op_disequal_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool (negb b)))))
  := @JsPrettyRules.red_expr_binary_op_disequal_1.

Definition historical_red_spec_equal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (ty1 ty2 : JsSyntax.type)
         (o : JsSyntax.out),
       @eq JsSyntax.type ty1 (JsCommon.type_of v1) ->
       @eq JsSyntax.type ty2 (JsCommon.type_of v2) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_1 ty1 ty2 v1 v2)
         o -> JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal v1 v2) o
  := @JsPrettyRules.red_spec_equal.

Definition historical_red_spec_equal_1_same_type :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (ty : JsSyntax.type)
         (b : bool),
       @eq bool b (JsPreliminary.equality_test_for_same_type ty v1 v2) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_1 ty ty v1 v2)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_equal_1_same_type.

Definition historical_red_spec_equal_1_diff_type :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (ty1 ty2 : JsSyntax.type)
         (ext : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       @eq JsPrettyInterm.ext_expr ext
         match
           LibLogic.classicT
             (and (@eq JsSyntax.type ty1 JsSyntax.type_null)
                (@eq JsSyntax.type ty2 JsSyntax.type_undef))
           return JsPrettyInterm.ext_expr
         with
         | left _ => JsPrettyInterm.spec_equal_2 true
         | right _ =>
             match
               LibLogic.classicT
                 (and (@eq JsSyntax.type ty1 JsSyntax.type_undef)
                    (@eq JsSyntax.type ty2 JsSyntax.type_null))
               return JsPrettyInterm.ext_expr
             with
             | left _ => JsPrettyInterm.spec_equal_2 true
             | right _ =>
                 match
                   LibLogic.classicT
                     (and (@eq JsSyntax.type ty1 JsSyntax.type_number)
                        (@eq JsSyntax.type ty2 JsSyntax.type_string))
                   return JsPrettyInterm.ext_expr
                 with
                 | left _ =>
                     JsPrettyInterm.spec_equal_3 v1
                       JsPrettyInterm.spec_to_number v2
                 | right _ =>
                     match
                       LibLogic.classicT
                         (and (@eq JsSyntax.type ty1 JsSyntax.type_string)
                            (@eq JsSyntax.type ty2 JsSyntax.type_number))
                       return JsPrettyInterm.ext_expr
                     with
                     | left _ =>
                         JsPrettyInterm.spec_equal_3 v2
                           JsPrettyInterm.spec_to_number v1
                     | right _ =>
                         match
                           LibLogic.classicT
                             (@eq JsSyntax.type ty1 JsSyntax.type_bool)
                           return JsPrettyInterm.ext_expr
                         with
                         | left _ =>
                             JsPrettyInterm.spec_equal_3 v2
                               JsPrettyInterm.spec_to_number v1
                         | right _ =>
                             match
                               LibLogic.classicT
                                 (@eq JsSyntax.type ty2 JsSyntax.type_bool)
                               return JsPrettyInterm.ext_expr
                             with
                             | left _ =>
                                 JsPrettyInterm.spec_equal_3 v1
                                   JsPrettyInterm.spec_to_number v2
                             | right _ =>
                                 match
                                   LibLogic.classicT
                                     (and
                                        (or
                                           (@eq JsSyntax.type ty1
                                              JsSyntax.type_string)
                                           (@eq JsSyntax.type ty1
                                              JsSyntax.type_number))
                                        (@eq JsSyntax.type ty2
                                           JsSyntax.type_object))
                                   return JsPrettyInterm.ext_expr
                                 with
                                 | left _ =>
                                     JsPrettyInterm.spec_equal_3 v1
                                       JsPrettyInterm.spec_to_primitive_auto
                                       v2
                                 | right _ =>
                                     match
                                       LibLogic.classicT
                                         (and
                                            (@eq JsSyntax.type ty1
                                               JsSyntax.type_object)
                                            (or
                                               (@eq JsSyntax.type ty2
                                                  JsSyntax.type_string)
                                               (@eq JsSyntax.type ty2
                                                  JsSyntax.type_number)))
                                       return JsPrettyInterm.ext_expr
                                     with
                                     | left _ =>
                                         JsPrettyInterm.spec_equal_3 v2
                                           JsPrettyInterm.spec_to_primitive_auto
                                           v1
                                     | right _ =>
                                         JsPrettyInterm.spec_equal_2 false
                                     end
                                 end
                             end
                         end
                     end
                 end
             end
         end ->
       JsPrettyRules.red_expr S C ext o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_1 ty1 ty2 v1 v2)
         o
  := @JsPrettyRules.red_spec_equal_1_diff_type.

Definition historical_red_spec_equal_2_return :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx) (b : bool),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_2 b)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_equal_2_return.

Definition historical_red_spec_equal_3_convert_and_recurse :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value)
         (K : JsSyntax.value -> JsPrettyInterm.ext_expr)
         (o2 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (K v2) o2 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_4 v1 o2) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal_3 v1 K v2) o
  := @JsPrettyRules.red_spec_equal_3_convert_and_recurse.

Definition historical_red_spec_equal_4_recurse :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_equal v1 v2) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_equal_4 v1
            (JsSyntax.out_ter S (JsSyntax.res_val v2))) o
  := @JsPrettyRules.red_spec_equal_4_recurse.

Definition historical_red_expr_binary_op_strict_equal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (b : bool),
       @eq bool b (JsPreliminary.strict_equality_test v1 v2) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_strict_equal v1
            v2)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_expr_binary_op_strict_equal.

Definition historical_red_expr_binary_op_strict_disequal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value) (b : bool),
       @eq bool b (negb (JsPreliminary.strict_equality_test v1 v2)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_strict_disequal
            v1 v2)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_expr_binary_op_strict_disequal.

Definition historical_red_expr_bitwise_op :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op) (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (v1 v2 : JsSyntax.value) (y1 : JsSyntax.specret BinNums.Z)
         (o : JsSyntax.out),
       JsCommon.bitwise_op op F ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_int32 v1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_bitwise_op_1 F y1 v2)
         o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o
  := @JsPrettyRules.red_expr_bitwise_op.

Definition historical_red_expr_bitwise_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (k1 : BinNums.Z) (v2 : JsSyntax.value)
         (y1 : JsSyntax.specret BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_int32 v2) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_bitwise_op_2 F k1 y1)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_bitwise_op_1 F (@JsSyntax.ret BinNums.Z S k1)
            v2) o
  := @JsPrettyRules.red_expr_bitwise_op_1.

Definition historical_red_expr_bitwise_op_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (F : BinNums.Z -> BinNums.Z -> BinNums.Z)
         (k1 k2 : BinNums.Z) (n : JsNumber.number),
       @eq JsNumber.number n (JsNumber.of_int (F k1 k2)) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_bitwise_op_2 F k1
            (@JsSyntax.ret BinNums.Z S k2))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_expr_bitwise_op_2.

Definition historical_red_expr_binary_op_lazy :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (op : JsSyntax.binary_op) (b_ret : bool) (e1 e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       JsCommon.lazy_op op b_ret ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e1) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_lazy_op_1 b_ret y1 e2)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_binary_op e1 op e2)) o
  := @JsPrettyRules.red_expr_binary_op_lazy.

Definition historical_red_expr_lazy_op_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b_ret : bool) (e2 : JsSyntax.expr) (v1 : JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_boolean v1) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_lazy_op_2 b_ret v1 o1 e2) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_lazy_op_1 b_ret
            (@JsSyntax.ret JsSyntax.value S v1) e2) o
  := @JsPrettyRules.red_expr_lazy_op_1.

Definition historical_red_expr_lazy_op_2_first :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b_ret b1 : bool) (e2 : JsSyntax.expr) (v1 : JsSyntax.value),
       @eq bool b1 b_ret ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_lazy_op_2 b_ret v1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool b1)))) e2)
         (JsSyntax.out_ter S (JsSyntax.res_val v1))
  := @JsPrettyRules.red_expr_lazy_op_2_first.

Definition historical_red_expr_lazy_op_2_second :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (b_ret b1 : bool) (e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       not (@eq bool b1 b_ret) ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e2) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_lazy_op_2_1 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_lazy_op_2 b_ret v1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool b1)))) e2) o
  := @JsPrettyRules.red_expr_lazy_op_2_second.

Definition historical_red_expr_lazy_op_2_second_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_lazy_op_2_1 (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_lazy_op_2_second_1.

Definition historical_red_expr_conditional :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e1 e2 e3 : JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv
            JsPrettyInterm.spec_to_boolean e1) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_conditional_1 y1 e2 e3) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_conditional e1 e2 e3)) o
  := @JsPrettyRules.red_expr_conditional.

Definition historical_red_expr_conditional_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (b : bool) (e2 e3 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @eq JsSyntax.expr e
         match LibLogic.classicT (@eq bool b true) return JsSyntax.expr with
         | left _ => e2
         | right _ => e3
         end ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_conditional_2 y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_conditional_1
            (JsPrettyInterm.vret S
               (JsSyntax.value_prim (JsSyntax.prim_bool b))) e2 e3) o
  := @JsPrettyRules.red_expr_conditional_1.

Definition historical_red_expr_conditional_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_conditional_2
            (@JsSyntax.ret JsSyntax.value S v))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_conditional_2.

Definition historical_red_expr_assign :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (opo : option JsSyntax.binary_op) (e1 e2 : JsSyntax.expr)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e1) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_assign_1 o1 opo e2) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_basic (JsSyntax.expr_assign e1 opo e2)) o
  := @JsPrettyRules.red_expr_assign.

Definition historical_red_expr_assign_1_simple :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e2) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_assign_4 (JsSyntax.res_normal rv) y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv))
            (@None JsSyntax.binary_op) e2) o
  := @JsPrettyRules.red_expr_assign_1_simple.

Definition historical_red_expr_assign_1_compound :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.binary_op)
         (e2 : JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value rv) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_assign_2 (JsSyntax.res_normal rv) y1 op e2) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv))
            (@Some JsSyntax.binary_op op) e2) o
  := @JsPrettyRules.red_expr_assign_1_compound.

Definition historical_red_expr_assign_2_compound_get_value :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.binary_op)
         (v1 : JsSyntax.value) (e2 : JsSyntax.expr)
         (y1 : JsSyntax.specret JsSyntax.value) (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e2) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_assign_3 (JsSyntax.res_normal rv) v1 op y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_2 (JsSyntax.res_normal rv)
            (@JsSyntax.ret JsSyntax.value S v1) op e2) o
  := @JsPrettyRules.red_expr_assign_2_compound_get_value.

Definition historical_red_expr_assign_3_compound_op :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (op : JsSyntax.binary_op)
         (v1 v2 : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_binary_op_3 op v1 v2)
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_assign_3' (JsSyntax.res_normal rv) o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_3 (JsSyntax.res_normal rv) v1 op
            (@JsSyntax.ret JsSyntax.value S v2)) o
  := @JsPrettyRules.red_expr_assign_3_compound_op.

Definition historical_red_expr_assign_3' :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (rv : JsSyntax.resvalue)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_assign_4 (JsSyntax.res_normal rv)
            (@JsSyntax.ret JsSyntax.value S v)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_3' (JsSyntax.res_normal rv)
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_expr_assign_3'.

Definition historical_red_expr_assign_4_put_value :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (v : JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_put_value rv v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_assign_5 v o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_4 (JsSyntax.res_normal rv)
            (@JsSyntax.ret JsSyntax.value S v)) o
  := @JsPrettyRules.red_expr_assign_4_put_value.

Definition historical_red_expr_assign_5_return :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv' : JsSyntax.resvalue) (v : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.expr_assign_5 v
            (JsSyntax.out_ter S (JsSyntax.res_normal rv')))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_expr_assign_5_return.

Definition historical_red_expr_binary_op_coma :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.expr_binary_op_3 JsSyntax.binary_op_coma v1 v2)
         (JsSyntax.out_ter S (JsSyntax.res_val v2))
  := @JsPrettyRules.red_expr_binary_op_coma.

Definition historical_red_spec_returns :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_returns o) o
  := @JsPrettyRules.red_spec_returns.

Definition historical_red_spec_prim_new_object_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (S' : JsSyntax.state) (l : JsSyntax.object_loc),
       let O1 :=
         JsCommon.object_new
           (JsSyntax.value_object
              (JsSyntax.object_loc_prealloc JsSyntax.prealloc_bool_proto))
           (String.String
              (Ascii.Ascii false true false false false false true false)
              (String.String
                 (Ascii.Ascii true true true true false true true false)
                 (String.String
                    (Ascii.Ascii true true true true false true true false)
                    (String.String
                       (Ascii.Ascii false false true true false true true
                          false)
                       (String.String
                          (Ascii.Ascii true false true false false true true
                             false)
                          (String.String
                             (Ascii.Ascii true false false false false true
                                true false)
                             (String.String
                                (Ascii.Ascii false true true true false true
                                   true false) String.EmptyString))))))) in
       let O :=
         JsSyntaxAux.object_with_primitive_value O1
           (JsSyntax.value_prim (JsSyntax.prim_bool b)) in
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_new_object (JsSyntax.prim_bool b))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_prim_new_object_bool.

Definition historical_red_spec_prim_new_object_number :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (n : JsNumber.number) (S' : JsSyntax.state)
         (l : JsSyntax.object_loc),
       let O1 :=
         JsCommon.object_new
           (JsSyntax.value_object
              (JsSyntax.object_loc_prealloc JsSyntax.prealloc_number_proto))
           (String.String
              (Ascii.Ascii false true true true false false true false)
              (String.String
                 (Ascii.Ascii true false true false true true true false)
                 (String.String
                    (Ascii.Ascii true false true true false true true false)
                    (String.String
                       (Ascii.Ascii false true false false false true true
                          false)
                       (String.String
                          (Ascii.Ascii true false true false false true true
                             false)
                          (String.String
                             (Ascii.Ascii false true false false true true
                                true false) String.EmptyString)))))) in
       let O :=
         JsSyntaxAux.object_with_primitive_value O1
           (JsSyntax.value_prim (JsSyntax.prim_number n)) in
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_new_object (JsSyntax.prim_number n))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_prim_new_object_number.

Definition historical_red_spec_prim_new_object_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string) (S' S'' : JsSyntax.state)
         (l : JsSyntax.object_loc),
       let O2 :=
         JsCommon.object_new
           (JsSyntax.value_object
              (JsSyntax.object_loc_prealloc JsSyntax.prealloc_string_proto))
           (String.String
              (Ascii.Ascii true true false false true false true false)
              (String.String
                 (Ascii.Ascii false false true false true true true false)
                 (String.String
                    (Ascii.Ascii false true false false true true true false)
                    (String.String
                       (Ascii.Ascii true false false true false true true
                          false)
                       (String.String
                          (Ascii.Ascii false true true true false true true
                             false)
                          (String.String
                             (Ascii.Ascii true true true false false true
                                true false) String.EmptyString)))))) in
       let O1 :=
         JsSyntaxAux.object_with_get_own_property O2
           JsSyntax.builtin_get_own_prop_string in
       let O :=
         JsSyntaxAux.object_with_primitive_value O1
           (JsSyntax.value_prim (JsSyntax.prim_string s)) in
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsCommon.object_set_property S' l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString))))))
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_constant
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int (LibInt.my_Z_of_nat (String.length s)))))))
         S'' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_new_object (JsSyntax.prim_string s))
         (JsSyntax.out_ter S'' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_prim_new_object_string.

Definition historical_red_spec_to_primitive_pref_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (prefo : option JsCommon.preftype),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_primitive (JsSyntax.value_prim w) prefo)
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim w)))
  := @JsPrettyRules.red_spec_to_primitive_pref_prim.

Definition historical_red_spec_to_primitive_pref_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (prefo : option JsCommon.preftype)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value l prefo) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_primitive (JsSyntax.value_object l) prefo) o
  := @JsPrettyRules.red_spec_to_primitive_pref_object.

Definition historical_red_spec_to_boolean :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (b : bool),
       @eq bool b (JsPreliminary.convert_value_to_boolean v) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_boolean v)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_to_boolean.

Definition historical_red_spec_to_number_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (n : JsNumber.number),
       @eq JsNumber.number n (JsPreliminary.convert_prim_to_number w) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_number (JsSyntax.value_prim w))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_spec_to_number_prim.

Definition historical_red_spec_to_number_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_primitive (JsSyntax.value_object l)
            (@Some JsCommon.preftype JsCommon.preftype_number)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_number (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_to_number_object.

Definition historical_red_spec_to_number_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (n : JsNumber.number),
       @eq JsNumber.number n (JsPreliminary.convert_prim_to_number w) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_to_number_1
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim w))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_spec_to_number_1.

Definition historical_red_spec_to_integer :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_integer_1 o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_integer v) o
  := @JsPrettyRules.red_spec_to_integer.

Definition historical_red_spec_to_integer_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (n n' : JsNumber.number),
       @eq JsNumber.number n' (JsPreliminary.convert_number_to_integer n) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_to_integer_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n'))))
  := @JsPrettyRules.red_spec_to_integer_1.

Definition historical_red_spec_to_string_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (s : String.string),
       @eq String.string s (JsPreliminary.convert_prim_to_string w) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string (JsSyntax.value_prim w))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_spec_to_string_prim.

Definition historical_red_spec_to_string_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_primitive (JsSyntax.value_object l)
            (@Some JsCommon.preftype JsCommon.preftype_string)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_to_string_object.

Definition historical_red_spec_to_string_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (s : String.string),
       @eq String.string s (JsPreliminary.convert_prim_to_string w) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_to_string_1
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim w))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_spec_to_string_1.

Definition historical_red_spec_to_object_undef_or_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))
         (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o
  := @JsPrettyRules.red_spec_to_object_undef_or_null.

Definition historical_red_spec_to_object_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (o : JsSyntax.out),
       not
         (or (@eq JsSyntax.prim w JsSyntax.prim_undef)
            (@eq JsSyntax.prim w JsSyntax.prim_null)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_prim_new_object w) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_object (JsSyntax.value_prim w)) o
  := @JsPrettyRules.red_spec_to_object_prim.

Definition historical_red_spec_to_object_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_object (JsSyntax.value_object l))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_to_object_object.

Definition historical_red_spec_check_object_coercible_undef_or_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))
         (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_check_object_coercible v) o
  := @JsPrettyRules.red_spec_check_object_coercible_undef_or_null.

Definition historical_red_spec_check_object_coercible_return :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       not
         (or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_check_object_coercible v)
         (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_check_object_coercible_return.

Definition historical_red_spec_object_get :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (B : JsSyntax.builtin_get) (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_get JsSyntax.object_get_ S l
         B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 B (JsSyntax.value_object l) l x) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get l x) o
  := @JsPrettyRules.red_spec_object_get.

Definition historical_red_spec_object_put :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (throw : bool) (B : JsSyntax.builtin_put)
         (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_put JsSyntax.object_put_ S l
         B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_1 B (JsSyntax.value_object l) l x v
            throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l x v throw) o
  := @JsPrettyRules.red_spec_object_put.

Definition historical_red_spec_object_can_put :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (B : JsSyntax.builtin_can_put) (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_can_put
         JsSyntax.object_can_put_ S l B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_1 B l x) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_can_put l x) o
  := @JsPrettyRules.red_spec_object_can_put.

Definition historical_red_spec_object_has_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (B : JsSyntax.builtin_has_prop) (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_has_prop
         JsSyntax.object_has_prop_ S l B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop_1 B l x) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop l x) o
  := @JsPrettyRules.red_spec_object_has_prop.

Definition historical_red_spec_object_delete :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool) (B : JsSyntax.builtin_delete)
         (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_delete
         JsSyntax.object_delete_ S l B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete_1 B l x throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete l x throw) o
  := @JsPrettyRules.red_spec_object_delete.

Definition historical_red_spec_object_default_value :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (prefo : option JsCommon.preftype)
         (B : JsSyntax.builtin_default_value) (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_default_value
         JsSyntax.object_default_value_ S l B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_1 B l prefo) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value l prefo) o
  := @JsPrettyRules.red_spec_object_default_value.

Definition historical_red_spec_object_define_own_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (B : JsSyntax.builtin_define_own_prop) (o : JsSyntax.out),
       @JsCommon.object_method JsSyntax.builtin_define_own_prop
         JsSyntax.object_define_own_prop_ S l B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1 B l x Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop.

Definition historical_red_spec_object_has_instance :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (B : JsSyntax.builtin_has_instance) (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.builtin_has_instance)
         JsSyntax.object_has_instance_ S l
         (@Some JsSyntax.builtin_has_instance B) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance_1 B l v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance l v) o
  := @JsPrettyRules.red_spec_object_has_instance.

Definition historical_red_spec_call :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (B : JsSyntax.call)
         (this : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.call) JsSyntax.object_call_ S
         l (@Some JsSyntax.call B) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_1 B l this args)
         o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call l this args) o
  := @JsPrettyRules.red_spec_call.

Definition historical_red_spec_constructor :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (B : JsSyntax.construct)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.construct)
         JsSyntax.object_construct_ S l (@Some JsSyntax.construct B) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_1 B l args)
         o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct l args) o
  := @JsPrettyRules.red_spec_constructor.

Definition historical_red_spec_call_1_prealloc :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (B : JsSyntax.prealloc) (lo : JsSyntax.object_loc)
         (this : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc B this args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_1 (JsSyntax.call_prealloc B) lo this args)
         o
  := @JsPrettyRules.red_spec_call_1_prealloc.

Definition historical_red_spec_construct_1_prealloc :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (B : JsSyntax.prealloc) (l : JsSyntax.object_loc)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc B args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1 (JsSyntax.construct_prealloc B) l
            args) o
  := @JsPrettyRules.red_spec_construct_1_prealloc.

Definition historical_red_spec_object_get_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name)
         (y1 : JsSyntax.specret JsSyntax.full_descriptor)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop l x) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get_2 vthis y1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_default vthis
            l x) o
  := @JsPrettyRules.red_spec_object_get_1_default.

Definition historical_red_spec_object_get_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_get_2 vthis
            (JsPrettyInterm.dret S JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_object_get_2_undef.

Definition historical_red_spec_object_get_2_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (Ad : JsSyntax.attributes_data)
         (v : JsSyntax.value),
       @eq JsSyntax.value v (JsSyntax.attributes_data_value Ad) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_get_2 vthis
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad))))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_object_get_2_data.

Definition historical_red_spec_object_get_2_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (Aa : JsSyntax.attributes_accessor)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_3 vthis
            (JsSyntax.attributes_accessor_get Aa)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_get_2 vthis
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_accessor_of Aa)))) o
  := @JsPrettyRules.red_spec_object_get_2_accessor.

Definition historical_red_spec_object_get_3_accessor_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_3 vthis
            (JsSyntax.value_prim JsSyntax.prim_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_object_get_3_accessor_undef.

Definition historical_red_spec_object_get_3_accessor_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (lf : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call lf vthis (@nil JsSyntax.value)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_3 vthis (JsSyntax.value_object lf))
         o
  := @JsPrettyRules.red_spec_object_get_3_accessor_object.

Definition historical_red_spec_object_can_put_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_2 l x y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_1
            JsSyntax.builtin_can_put_default l x) o
  := @JsPrettyRules.red_spec_object_can_put_1_default.

Definition historical_red_spec_object_can_put_2_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Aa : JsSyntax.attributes_accessor) (b : bool),
       @eq bool b
         match
           LibLogic.classicT
             (@eq JsSyntax.value (JsSyntax.attributes_accessor_set Aa)
                (JsSyntax.value_prim JsSyntax.prim_undef))
           return bool
         with
         | left _ => false
         | right _ => true
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_2 l x
            (JsPrettyInterm.dret S0
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_accessor_of Aa))))
         (JsSyntax.out_ter S0
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_2_accessor.

Definition historical_red_spec_object_can_put_2_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Ad : JsSyntax.attributes_data) (b : bool),
       @eq bool b (JsSyntax.attributes_data_writable Ad) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_2 l x
            (JsPrettyInterm.dret S0
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad))))
         (JsSyntax.out_ter S0
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_2_data.

Definition historical_red_spec_object_can_put_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (lproto : JsSyntax.value),
       JsCommon.object_proto S l lproto ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_4 l x lproto) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_can_put_2 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef)) o
  := @JsPrettyRules.red_spec_object_can_put_2_undef.

Definition historical_red_spec_object_can_put_4_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (b : bool),
       JsCommon.object_extensible S l b ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_4 l x
            (JsSyntax.value_prim JsSyntax.prim_null))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_4_null.

Definition historical_red_spec_object_can_put_4_not_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (lproto : JsSyntax.object_loc)
         (y1 : JsSyntax.specret JsSyntax.full_descriptor)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop lproto x) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_can_put_5 l y1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_4 l x
            (JsSyntax.value_object lproto)) o
  := @JsPrettyRules.red_spec_object_can_put_4_not_null.

Definition historical_red_spec_object_can_put_5_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsCommon.object_extensible S l b ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_can_put_5 l
            (JsPrettyInterm.dret S JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_5_undef.

Definition historical_red_spec_object_can_put_5_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Aa : JsSyntax.attributes_accessor)
         (b : bool),
       @eq bool b
         match
           LibLogic.classicT
             (@eq JsSyntax.value (JsSyntax.attributes_accessor_set Aa)
                (JsSyntax.value_prim JsSyntax.prim_undef))
           return bool
         with
         | left _ => false
         | right _ => true
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_can_put_5 l
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_accessor_of Aa))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_5_accessor.

Definition historical_red_spec_object_can_put_5_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Ad : JsSyntax.attributes_data)
         (bext : bool) (o : JsSyntax.out),
       JsCommon.object_extensible S l bext ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_6 Ad bext) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_can_put_5 l
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad)))) o
  := @JsPrettyRules.red_spec_object_can_put_5_data.

Definition historical_red_spec_object_can_put_6_extens_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Ad : JsSyntax.attributes_data),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_6 Ad false)
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_object_can_put_6_extens_false.

Definition historical_red_spec_object_can_put_6_extens_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Ad : JsSyntax.attributes_data) (b : bool),
       @eq bool b (JsSyntax.attributes_data_writable Ad) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_can_put_6 Ad true)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_can_put_6_extens_true.

Definition historical_red_spec_object_put_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_can_put l x) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_2 vthis l x v throw o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_1 JsSyntax.builtin_put_default vthis
            l x v throw) o
  := @JsPrettyRules.red_spec_object_put_1_default.

Definition historical_red_spec_object_put_2_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_void throw JsSyntax.native_error_type)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_2 vthis l x v throw
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_object_put_2_false.

Definition historical_red_spec_object_put_2_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_3 vthis l x v throw y) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_2 vthis l x v throw
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_put_2_true.

Definition historical_red_spec_object_put_3_data_object :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lthis l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (throw : bool) (Ad : JsSyntax.attributes_data)
         (Desc : JsSyntax.descriptor) (o1 o : JsSyntax.out),
       @eq JsSyntax.descriptor Desc
         (JsSyntax.descriptor_intro (@Some JsSyntax.value v)
            (@None bool) (@None JsSyntax.value) (@None JsSyntax.value)
            (@None bool) (@None bool)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x Desc throw) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_put_5 o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_3 (JsSyntax.value_object lthis) l x
            v throw
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad)))) o
  := @JsPrettyRules.red_spec_object_put_3_data_object.

Definition historical_red_spec_object_put_3_data_prim :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (wthis : JsSyntax.prim) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_void throw JsSyntax.native_error_type)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_3 (JsSyntax.value_prim wthis) l x v
            throw
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad)))) o
  := @JsPrettyRules.red_spec_object_put_3_data_prim.

Definition historical_red_spec_object_put_3_not_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (Aa : JsSyntax.attributes_accessor)
         (y1 : JsSyntax.specret JsSyntax.full_descriptor)
         (o : JsSyntax.out) (D : JsSyntax.full_descriptor),
       or (@eq JsSyntax.full_descriptor D JsSyntax.full_descriptor_undef)
         (@eq JsSyntax.full_descriptor D
            (JsSyntax.full_descriptor_some
               (JsSyntax.attributes_accessor_of Aa))) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop l x) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_4 vthis l x v throw y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_3 vthis l x v throw
            (@JsSyntax.ret JsSyntax.full_descriptor S D)) o
  := @JsPrettyRules.red_spec_object_put_3_not_data.

Definition historical_red_spec_object_put_4_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vsetter : JsSyntax.value) (lfsetter : JsSyntax.object_loc)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (Aa : JsSyntax.attributes_accessor)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.value vsetter (JsSyntax.attributes_accessor_set Aa) ->
       not
         (@eq JsSyntax.value vsetter
            (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       @eq JsSyntax.value vsetter (JsSyntax.value_object lfsetter) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call lfsetter vthis
            (@cons JsSyntax.value v (@nil JsSyntax.value))) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_put_5 o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_4 vthis l x v throw
            (JsPrettyInterm.dret S
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_accessor_of Aa)))) o
  := @JsPrettyRules.red_spec_object_put_4_accessor.

Definition historical_red_spec_object_put_4_not_accessor_object :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (D : JsSyntax.full_descriptor) (lthis l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (v : JsSyntax.value)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (Desc : JsSyntax.descriptor) (o1 o : JsSyntax.out),
       or (@eq JsSyntax.full_descriptor D JsSyntax.full_descriptor_undef)
         (@eq JsSyntax.full_descriptor D
            (JsSyntax.full_descriptor_some (JsSyntax.attributes_data_of Ad))) ->
       @eq JsSyntax.descriptor Desc
         (JsCommon.descriptor_intro_data v true true true) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x Desc throw) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_put_5 o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_4 (JsSyntax.value_object lthis) l x
            v throw (JsPrettyInterm.dret S D)) o
  := @JsPrettyRules.red_spec_object_put_4_not_accessor_object.

Definition historical_red_spec_object_put_4_not_accessor_prim :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (wthis : JsSyntax.prim) (D : JsSyntax.full_descriptor)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (throw : bool) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out),
       or (@eq JsSyntax.full_descriptor D JsSyntax.full_descriptor_undef)
         (@eq JsSyntax.full_descriptor D
            (JsSyntax.full_descriptor_some (JsSyntax.attributes_data_of Ad))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_void throw JsSyntax.native_error_type)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_4 (JsSyntax.value_prim wthis) l x v
            throw (JsPrettyInterm.dret S D)) o
  := @JsPrettyRules.red_spec_object_put_4_not_accessor_prim.

Definition historical_red_spec_object_put_5_return :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_put_5
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)))
         (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_object_put_5_return.

Definition historical_red_spec_object_has_prop_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (y1 : JsSyntax.specret JsSyntax.full_descriptor)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop l x) y1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop_2 y1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop_1
            JsSyntax.builtin_has_prop_default l x) o
  := @JsPrettyRules.red_spec_object_has_prop_1_default.

Definition historical_red_spec_object_has_prop_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (D : JsSyntax.full_descriptor) (b : bool),
       @eq bool b
         match
           LibLogic.classicT
             (@eq JsSyntax.full_descriptor D JsSyntax.full_descriptor_undef)
           return bool
         with
         | left _ => false
         | right _ => true
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_has_prop_2
            (@JsSyntax.ret JsSyntax.full_descriptor S D))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_has_prop_2.

Definition historical_red_spec_object_delete_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete_2 l x throw y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete_1 JsSyntax.builtin_delete_default
            l x throw) o
  := @JsPrettyRules.red_spec_object_delete_1_default.

Definition historical_red_spec_object_delete_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_delete_2 l x throw
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_delete_2_undef.

Definition historical_red_spec_object_delete_2_some_configurable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool) (A : JsSyntax.attributes) (S' : JsSyntax.state),
       @eq bool (JsCommon.attributes_configurable A) true ->
       JsCommon.object_rem_property S l x S' ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_delete_2 l x throw
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A)))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_delete_2_some_configurable.

Definition historical_red_spec_object_delete_3_some_non_configurable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool) (A : JsSyntax.attributes) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst throw JsSyntax.native_error_type
            (JsSyntax.value_prim (JsSyntax.prim_bool false))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_delete_2 l x throw
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_object_delete_3_some_non_configurable.

Definition historical_red_spec_object_default_value_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (prefo : option JsCommon.preftype)
         (pref : JsCommon.preftype) (o : JsSyntax.out),
       @eq JsCommon.preftype pref
         (@LibOption.unsome_default JsCommon.preftype
            JsCommon.preftype_number prefo) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_2 l pref
            (JsCommon.other_preftypes pref)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_1
            JsSyntax.builtin_default_value_default l prefo) o
  := @JsPrettyRules.red_spec_object_default_value_1_default.

Definition historical_red_spec_object_default_value_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (pref1 pref2 : JsCommon.preftype)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_sub_1 l
            (JsCommon.method_of_preftype pref1)
            (JsPrettyInterm.spec_object_default_value_3 l pref2)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_2 l pref1 pref2) o
  := @JsPrettyRules.red_spec_object_default_value_2.

Definition historical_red_spec_object_default_value_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (pref2 : JsCommon.preftype)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_sub_1 l
            (JsCommon.method_of_preftype pref2)
            JsPrettyInterm.spec_object_default_value_4) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_3 l pref2) o
  := @JsPrettyRules.red_spec_object_default_value_3.

Definition historical_red_spec_object_default_value_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C JsPrettyInterm.spec_object_default_value_4
         o
  := @JsPrettyRules.red_spec_object_default_value_4.

Definition historical_red_spec_object_default_value_sub_1 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get l x) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_sub_2 l o1 K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_sub_1 l x K) o
  := @JsPrettyRules.red_spec_object_default_value_sub_1.

Definition historical_red_spec_object_default_value_sub_2_not_callable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       JsCommon.callable S v (@None JsSyntax.call) ->
       JsPrettyRules.red_expr S C K o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_default_value_sub_2 l
            (JsSyntax.out_ter S (JsSyntax.res_val v)) K) o
  := @JsPrettyRules.red_spec_object_default_value_sub_2_not_callable.

Definition historical_red_spec_object_default_value_sub_2_callable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lfunc l : JsSyntax.object_loc) (v : JsSyntax.value)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out)
         (B : JsSyntax.call) (o1 : JsSyntax.out),
       JsCommon.callable S v (@Some JsSyntax.call B) ->
       @eq JsSyntax.value v (JsSyntax.value_object lfunc) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call lfunc (JsSyntax.value_object l)
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_default_value_sub_3 o1 K) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_default_value_sub_2 l
            (JsSyntax.out_ter S (JsSyntax.res_val v)) K) o
  := @JsPrettyRules.red_spec_object_default_value_sub_2_callable.

Definition historical_red_spec_object_default_value_sub_3_prim :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (K : JsPrettyInterm.ext_expr) (w : JsSyntax.prim),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_default_value_sub_3
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim w))) K)
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_prim w)))
  := @JsPrettyRules.red_spec_object_default_value_sub_3_prim.

Definition historical_red_spec_object_default_value_sub_3_object :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C K o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_default_value_sub_3
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
            K) o
  := @JsPrettyRules.red_spec_object_default_value_sub_3_object.

Definition historical_red_spec_object_define_own_prop_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_2 l x Desc throw y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l x Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_1_default.

Definition historical_red_spec_object_define_own_prop_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (D : JsSyntax.full_descriptor) (bext : bool)
         (o : JsSyntax.out),
       JsCommon.object_extensible S l bext ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_3 l x Desc throw D bext)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_define_own_prop_2 l x Desc throw
            (@JsSyntax.ret JsSyntax.full_descriptor S D)) o
  := @JsPrettyRules.red_spec_object_define_own_prop_2.

Definition historical_red_spec_object_define_own_prop_3_undef_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_3 l x Desc throw
            JsSyntax.full_descriptor_undef false) o
  := @JsPrettyRules.red_spec_object_define_own_prop_3_undef_false.

Definition historical_red_spec_object_define_own_prop_3_undef_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (A : JsSyntax.attributes) (S' : JsSyntax.state),
       @eq JsSyntax.attributes A
         match
           LibLogic.classicT
             (or (JsCommon.descriptor_is_generic Desc)
                (JsCommon.descriptor_is_data Desc))
           return JsSyntax.attributes
         with
         | left _ =>
             JsSyntax.attributes_data_of
               (JsCommon.attributes_data_of_descriptor Desc)
         | right _ =>
             JsSyntax.attributes_accessor_of
               (JsCommon.attributes_accessor_of_descriptor Desc)
         end ->
       JsCommon.object_set_property S l x A S' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_3 l x Desc throw
            JsSyntax.full_descriptor_undef true)
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_3_undef_true.

Definition historical_red_spec_object_define_own_prop_3_includes :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw bext : bool),
       JsCommon.descriptor_contains (JsCommon.descriptor_of_attributes A)
         Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_3 l x Desc throw
            (JsSyntax.full_descriptor_some A) bext)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_3_includes.

Definition historical_red_spec_object_define_own_prop_3_not_include :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out) (bext : bool),
       not
         (JsCommon.descriptor_contains (JsCommon.descriptor_of_attributes A)
            Desc) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_4 l x A Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_3 l x Desc throw
            (JsSyntax.full_descriptor_some A) bext) o
  := @JsPrettyRules.red_spec_object_define_own_prop_3_not_include.

Definition historical_red_spec_object_define_own_prop_4_reject :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.attributes_change_enumerable_on_non_configurable A Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_4 l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_4_reject.

Definition historical_red_spec_object_define_own_prop_4_not_reject :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       not (JsCommon.attributes_change_enumerable_on_non_configurable A Desc) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_5 l x A Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_4 l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_4_not_reject.

Definition historical_red_spec_object_define_own_prop_5_generic :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.descriptor_is_generic Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_write l x A Desc throw)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_5 l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_5_generic.

Definition historical_red_spec_object_define_own_prop_5_a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       not
         (@eq Prop (JsCommon.attributes_is_data A)
            (JsCommon.descriptor_is_data Desc)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6a l x A Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_5 l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_5_a.

Definition historical_red_spec_object_define_own_prop_6a_reject :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6a l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6a_reject.

Definition historical_red_spec_object_define_own_prop_6a_accept :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A A' : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) true ->
       @eq JsSyntax.attributes A'
         match A return JsSyntax.attributes with
         | JsSyntax.attributes_data_of Ad =>
             JsSyntax.attributes_accessor_of
               (JsCommon.attributes_accessor_of_attributes_data Ad)
         | JsSyntax.attributes_accessor_of Aa =>
             JsSyntax.attributes_data_of
               (JsCommon.attributes_data_of_attributes_accessor Aa)
         end ->
       JsCommon.object_set_property S l x A' S' ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_write l x A' Desc throw)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6a l x A Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6a_accept.

Definition historical_red_spec_object_define_own_prop_5_b :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Ad : JsSyntax.attributes_data) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.descriptor_is_data Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6b l x
            (JsSyntax.attributes_data_of Ad) Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_5 l x
            (JsSyntax.attributes_data_of Ad) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_5_b.

Definition historical_red_spec_object_define_own_prop_6b_false_reject :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Ad : JsSyntax.attributes_data) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.attributes_change_data_on_non_configurable Ad Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6b l x
            (JsSyntax.attributes_data_of Ad) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6b_false_reject.

Definition historical_red_spec_object_define_own_prop_6b_false_accept :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Ad : JsSyntax.attributes_data) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       not (JsCommon.attributes_change_data_on_non_configurable Ad Desc) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_write l x
            (JsSyntax.attributes_data_of Ad) Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6b l x
            (JsSyntax.attributes_data_of Ad) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6b_false_accept.

Definition historical_red_spec_object_define_own_prop_5_c :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Aa : JsSyntax.attributes_accessor) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.descriptor_is_accessor Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6c l x
            (JsSyntax.attributes_accessor_of Aa) Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_5 l x
            (JsSyntax.attributes_accessor_of Aa) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_5_c.

Definition historical_red_spec_object_define_own_prop_6c_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Aa : JsSyntax.attributes_accessor) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       JsCommon.attributes_change_accessor_on_non_configurable Aa Desc ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6c l x
            (JsSyntax.attributes_accessor_of Aa) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6c_1.

Definition historical_red_spec_object_define_own_prop_6c_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Aa : JsSyntax.attributes_accessor) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out),
       not (JsCommon.attributes_change_accessor_on_non_configurable Aa Desc) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_write l x
            (JsSyntax.attributes_accessor_of Aa) Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_6c l x
            (JsSyntax.attributes_accessor_of Aa) Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_6c_2.

Definition historical_red_spec_object_define_own_prop_write :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes) (Desc : JsSyntax.descriptor)
         (throw : bool) (A' : JsSyntax.attributes),
       @eq JsSyntax.attributes A' (JsCommon.attributes_update A Desc) ->
       JsCommon.object_set_property S l x A' S' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_write l x A Desc throw)
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_write.

Definition historical_red_spec_object_define_own_prop_reject :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (throw : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst throw JsSyntax.native_error_type
            (JsSyntax.value_prim (JsSyntax.prim_bool false))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_reject.

Definition historical_red_spec_object_define_own_prop_array_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (x : JsSyntax.prop_name) (throw : bool) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_2 l x Desc throw y)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_array l x Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_1.

Definition historical_red_spec_object_define_own_prop_array_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (x : JsSyntax.prop_name) (throw : bool) (o : JsSyntax.out)
         (Ad : JsSyntax.attributes_data) (v : JsSyntax.value),
       @eq JsSyntax.value v (JsSyntax.attributes_data_value Ad) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_2_1 l x Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_2 l x Desc throw
            (@JsSyntax.specret_val JsSyntax.full_descriptor S'
               (JsSyntax.full_descriptor_some
                  (JsSyntax.attributes_data_of Ad)))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_2.

Definition historical_red_spec_object_define_own_prop_array_2_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (x : JsSyntax.prop_name) (throw : bool) (v : JsSyntax.value)
         (w : JsSyntax.prim) (y : JsSyntax.specret BinNums.Z)
         (o : JsSyntax.out) (Ad : JsSyntax.attributes_data),
       @eq JsSyntax.value v (JsSyntax.value_prim w) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 v) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_3_4 l x
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_2_1 l x Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) v) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_2_1.

Definition historical_red_spec_object_define_own_prop_array_branch_3_4_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (throw : bool) (oldLen : BinNums.Z) (o : JsSyntax.out)
         (Ad : JsSyntax.attributes_data),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3 l Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_3_4 l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString)))))) Desc
            throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (@JsSyntax.ret BinNums.Z S oldLen)) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_3_4_3.

Definition historical_red_spec_object_define_own_prop_array_branch_3_4_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (oldLen : BinNums.Z) (o : JsSyntax.out)
         (Ad : JsSyntax.attributes_data),
       not
         (@eq JsSyntax.prop_name x
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5 l x
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_3_4 l x
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (@JsSyntax.ret BinNums.Z S oldLen)) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_3_4_4.

Definition historical_red_spec_object_define_own_prop_array_branch_4_5 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (oldLen : BinNums.Z) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out) (y : JsSyntax.specret BinNums.Z),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32
            (JsSyntax.value_prim (JsSyntax.prim_string x))) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5_a l x y
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5 l x
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_4_5.

Definition historical_red_spec_object_define_own_prop_array_branch_4_5_a :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (ilen : BinNums.Z) (o1 : JsSyntax.out) (Desc : JsSyntax.descriptor)
         (throw : bool) (oldLen : BinNums.Z) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int ilen)))) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5_b l x
            ilen o1 Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5_a l x
            (@JsSyntax.ret BinNums.Z S' ilen) Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_4_5_a.

Definition historical_red_spec_object_define_own_prop_array_branch_4_5_b_4 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (ilen : BinNums.Z) (slen : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (oldLen : BinNums.Z)
         (o : JsSyntax.out),
       and (@eq JsSyntax.prop_name x slen)
         (not
            (@eq BinNums.Z ilen
               (BinNums.Zpos
                  (BinNums.xI
                     (BinNums.xI
                        (BinNums.xI
                           (BinNums.xI
                              (BinNums.xI
                                 (BinNums.xI
                                    (BinNums.xI
                                       (BinNums.xI
                                          (BinNums.xI
                                             (BinNums.xI
                                                (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI BinNums.xH)))))))))))))))))))))))))))))))))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_4a l x Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5_b l x
            ilen
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string slen)))) Desc
            throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_4_5_b_4.

Definition historical_red_spec_object_define_own_prop_array_branch_4_5_b_5 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (ilen : BinNums.Z) (slen : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (oldLen : BinNums.Z)
         (o : JsSyntax.out),
       not
         (and (@eq JsSyntax.prop_name x slen)
            (not
               (@eq BinNums.Z ilen
                  (BinNums.Zpos
                     (BinNums.xI
                        (BinNums.xI
                           (BinNums.xI
                              (BinNums.xI
                                 (BinNums.xI
                                    (BinNums.xI
                                       (BinNums.xI
                                          (BinNums.xI
                                             (BinNums.xI
                                                (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI
                                                  (BinNums.xI BinNums.xH))))))))))))))))))))))))))))))))))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_5 l x Desc throw)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_branch_4_5_b l x
            ilen
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string slen)))) Desc
            throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_branch_4_5_b_5.

Definition historical_red_spec_object_define_own_prop_array_4a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (oldLen : BinNums.Z)
         (y : JsSyntax.specret BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32
            (JsSyntax.value_prim (JsSyntax.prim_string x))) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4b l x y Desc
            throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4a l x Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4a.

Definition historical_red_spec_object_define_own_prop_array_4b :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (index : BinNums.Z) (Desc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (o : JsSyntax.out),
       and (@LibOrder.le BinNums.Z LibInt.le_int_inst oldLen index)
         (not (LibReflect.istrue (JsSyntax.attributes_data_writable Ad))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4b l x
            (@JsSyntax.ret BinNums.Z S' index) Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4b.

Definition historical_red_spec_object_define_own_prop_array_4c :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (index : BinNums.Z) (Desc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (o1 o : JsSyntax.out),
       not
         (and (@LibOrder.le BinNums.Z LibInt.le_int_inst oldLen index)
            (not (LibReflect.istrue (JsSyntax.attributes_data_writable Ad)))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l x Desc false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_4c l index Desc
            throw oldLen
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4b l x
            (@JsSyntax.ret BinNums.Z S' index) Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4c.

Definition historical_red_spec_object_define_own_prop_array_4c_d :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (index : BinNums.Z)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (oldLen : BinNums.Z) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4c l index Desc
            throw oldLen
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4c_d.

Definition historical_red_spec_object_define_own_prop_array_4c_e :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (index : BinNums.Z)
         (Desc Desc' : JsSyntax.descriptor) (throw : bool)
         (oldLen : BinNums.Z) (Ad : JsSyntax.attributes_data)
         (o : JsSyntax.out),
       @LibOrder.le BinNums.Z LibInt.le_int_inst oldLen index ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_value
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (@Some JsSyntax.value
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int
                        (BinInt.Z.add index (BinNums.Zpos BinNums.xH))))))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString)))))) Desc'
            false) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4c l index Desc
            throw oldLen
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4c_e.

Definition historical_red_spec_object_define_own_prop_array_4f :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (index : BinNums.Z)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (oldLen : BinNums.Z) (Ad : JsSyntax.attributes_data),
       not (@LibOrder.le BinNums.Z LibInt.le_int_inst oldLen index) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_4c l index Desc
            throw oldLen
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_array_4f.

Definition historical_red_spec_object_define_own_prop_array_5 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l x Desc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_5 l x Desc throw)
         o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_5.

Definition historical_red_spec_object_define_own_prop_array_3_3a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (throw : bool) (oldLen : BinNums.Z),
       JsSyntax.out ->
       forall (Ad : JsSyntax.attributes_data) (o0 : JsSyntax.out),
       @eq (option JsSyntax.value) (JsSyntax.descriptor_value Desc)
         (@None JsSyntax.value) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString)))))) Desc
            throw) o0 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3 l Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o0
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3_3a.

Definition historical_red_spec_object_define_own_prop_array_3_3c :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z) (Desc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (o : JsSyntax.out),
       @eq (option JsSyntax.value) (JsSyntax.descriptor_value Desc)
         (@Some JsSyntax.value v) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 v) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3c l v y Desc
            throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3 l Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3_3c.

Definition historical_red_spec_object_define_own_prop_array_3c :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (ilen : BinNums.Z) (Desc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3d_e l o1 ilen
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3c l v
            (@JsSyntax.ret BinNums.Z S' ilen) Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3c.

Definition historical_red_spec_object_define_own_prop_array_3d :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (ilen : BinNums.Z)
         (nlen : JsNumber.number) (Desc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (o : JsSyntax.out),
       not (@eq JsNumber.number (JsNumber.of_int ilen) nlen) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_error JsSyntax.native_error_range) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3d_e l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number nlen)))) ilen
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3d.

Definition historical_red_spec_object_define_own_prop_array_3e :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (ilen : BinNums.Z)
         (nlen : JsNumber.number) (newLenDesc : JsSyntax.descriptor)
         (throw : bool) (Ad : JsSyntax.attributes_data)
         (oldLen : BinNums.Z) (Desc : JsSyntax.descriptor)
         (o : JsSyntax.out),
       @eq JsNumber.number (JsNumber.of_int ilen) nlen ->
       @eq JsSyntax.descriptor newLenDesc
         (JsSyntaxAux.descriptor_with_value Desc
            (@Some JsSyntax.value
               (JsSyntax.value_prim
                  (JsSyntax.prim_number (JsNumber.of_int ilen))))) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3f_g l ilen oldLen
            newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3d_e l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number nlen)))) ilen
            Desc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)) oldLen) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3e.

Definition historical_red_spec_object_define_own_prop_array_3f :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oldLen newLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       @LibOrder.le BinNums.Z LibInt.le_int_inst oldLen newLen ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            newLenDesc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3f_g l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3f.

Definition historical_red_spec_object_define_own_prop_array_3g :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       not (LibReflect.istrue (JsSyntax.attributes_data_writable Ad)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3f_g l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3g.

Definition historical_red_spec_object_define_own_prop_array_3g_to_h :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       LibReflect.istrue (JsSyntax.attributes_data_writable Ad) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3h_i l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3f_g l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3g_to_h.

Definition historical_red_spec_object_define_own_prop_array_3h :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       or
         (@eq (option bool) (JsSyntax.descriptor_writable newLenDesc)
            (@None bool))
         (@eq (option bool) (JsSyntax.descriptor_writable newLenDesc)
            (@Some bool true)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3j l newLen oldLen
            newLenDesc true throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3h_i l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3h.

Definition historical_red_spec_object_define_own_prop_array_3i :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       @eq (option bool) (JsSyntax.descriptor_writable newLenDesc)
         (@Some bool false) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3j l newLen oldLen
            (JsSyntaxAux.descriptor_with_writable newLenDesc
               (@Some bool true)) false throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3h_i l newLen
            oldLen newLenDesc throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3i.

Definition historical_red_spec_object_define_own_prop_array_3j :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (Ad : JsSyntax.attributes_data) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            newLenDesc throw) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3k_l l o1 newLen
            oldLen newLenDesc newWritable throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3j l newLen oldLen
            newLenDesc newWritable throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3j.

Definition historical_red_spec_object_define_own_prop_array_3k :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (Ad : JsSyntax.attributes_data),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3k_l l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) newLen
            oldLen newLenDesc newWritable throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad)))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3k.

Definition historical_red_spec_object_define_own_prop_array_to_3l :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (Ad : JsSyntax.attributes_data) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l l newLen oldLen
            newLenDesc newWritable throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3k_l l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) newLen
            oldLen newLenDesc newWritable throw
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Ad))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_to_3l.

Definition historical_red_spec_object_define_own_prop_array_3l_condition_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (o : JsSyntax.out),
       @LibOrder.lt BinNums.Z
         (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) newLen oldLen ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii l newLen
            (BinInt.Z.sub oldLen (BinNums.Zpos BinNums.xH)) newLenDesc
            newWritable throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l l newLen oldLen
            newLenDesc newWritable throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_condition_true.

Definition historical_red_spec_object_define_own_prop_array_3l_ii :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int oldLen)))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii_1 l newLen
            oldLen newLenDesc newWritable throw o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii l newLen
            oldLen newLenDesc newWritable throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_ii.

Definition historical_red_spec_object_define_own_prop_array_3l_ii_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (newLen oldLen : BinNums.Z) (newLenDesc : JsSyntax.descriptor)
         (newWritable throw : bool) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_delete l x false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii_2 l newLen
            oldLen newLenDesc newWritable throw o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii_1 l newLen
            oldLen newLenDesc newWritable throw
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_ii_1.

Definition historical_red_spec_object_define_own_prop_array_3l_ii_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l l newLen oldLen
            newLenDesc newWritable throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii_2 l newLen
            oldLen newLenDesc newWritable throw
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_ii_2.

Definition historical_red_spec_object_define_own_prop_array_3l_ii_2_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_1 l oldLen
            newLenDesc newWritable throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_ii_2 l newLen
            oldLen newLenDesc newWritable throw
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_ii_2_3.

Definition historical_red_spec_object_define_own_prop_array_3l_iii_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (oldLen : BinNums.Z)
         (newLenDesc newLenDesc' : JsSyntax.descriptor)
         (newWritable throw : bool) (o : JsSyntax.out),
       @eq JsSyntax.descriptor newLenDesc'
         (JsSyntaxAux.descriptor_with_value newLenDesc
            (@Some JsSyntax.value
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int
                        (BinInt.Z.add oldLen (BinNums.Zpos BinNums.xH))))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_2 l
            newLenDesc' newWritable throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_1 l oldLen
            newLenDesc newWritable throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_iii_1.

Definition historical_red_spec_object_define_own_prop_array_3l_iii_2_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLenDesc : JsSyntax.descriptor)
         (o : JsSyntax.out) (throw : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_3 l
            (JsSyntaxAux.descriptor_with_writable newLenDesc
               (@Some bool false)) throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_2 l
            newLenDesc false throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_iii_2_false.

Definition historical_red_spec_object_define_own_prop_array_3l_iii_2_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLenDesc : JsSyntax.descriptor)
         (o : JsSyntax.out) (throw : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_3 l
            newLenDesc throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_2 l
            newLenDesc true throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_iii_2_true.

Definition historical_red_spec_object_define_own_prop_array_3l_iii_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLenDesc : JsSyntax.descriptor)
         (o1 o : JsSyntax.out) (throw : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            newLenDesc false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_4 l throw
            o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_3 l
            newLenDesc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_iii_3.

Definition historical_red_spec_object_define_own_prop_array_3l_iii_4 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b throw : bool),
       JsSyntax.out ->
       forall o : JsSyntax.out,
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l_iii_4 l throw
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_iii_4.

Definition historical_red_spec_object_define_own_prop_array_3l_condition_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (newLen oldLen : BinNums.Z)
         (newLenDesc : JsSyntax.descriptor) (newWritable throw : bool)
         (o : JsSyntax.out),
       not
         (@LibOrder.lt BinNums.Z
            (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) newLen oldLen) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3m_n l newWritable)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3l l newLen oldLen
            newLenDesc newWritable throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3l_condition_false.

Definition historical_red_spec_object_define_own_prop_array_3m :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            (JsSyntax.descriptor_intro (@None JsSyntax.value)
               (@Some bool false) (@None JsSyntax.value)
               (@None JsSyntax.value) (@None bool)
               (@None bool)) false) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3m_n l false) o
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3m.

Definition historical_red_spec_object_define_own_prop_array_3n :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_array_3m_n l true)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_array_3n.

Definition historical_red_spec_prim_value_get :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (x : JsSyntax.prop_name)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_value_get_1 v x o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_prim_value_get v x) o
  := @JsPrettyRules.red_spec_prim_value_get.

Definition historical_red_spec_prim_value_get_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (x : JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_default v l x)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_prim_value_get_1 v x
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_prim_value_get_1.

Definition historical_red_spec_ref_put_value_value :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v vnew : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_ref) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_value v) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_value.

Definition historical_red_spec_ref_put_value_ref_a_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (vnew : JsSyntax.value)
         (o : JsSyntax.out),
       JsCommon.ref_is_unresolvable r ->
       @eq bool (JsSyntax.ref_strict r) true ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_ref) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_ref_a_1.

Definition historical_red_spec_ref_put_value_ref_a_2 :
       forall (o : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (vnew : JsSyntax.value),
       JsCommon.ref_is_unresolvable r ->
       @eq bool (JsSyntax.ref_strict r) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global)
            (JsSyntax.ref_name r) vnew JsCommon.throw_false) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_ref_a_2.

Definition historical_red_spec_ref_put_value_ref_b_has_primitive_base :
       forall (v : JsSyntax.value) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (vnew : JsSyntax.value) (o : JsSyntax.out),
       JsCommon.ref_is_property r ->
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_value v) ->
       JsCommon.ref_has_primitive_base r ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_value_put v (JsSyntax.ref_name r) vnew
            (JsSyntax.ref_strict r)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_ref_b_has_primitive_base.

Definition historical_red_spec_ref_put_value_ref_b_has_not_primitive_base :
       forall (l : JsSyntax.object_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (vnew : JsSyntax.value) (o : JsSyntax.out),
       JsCommon.ref_is_property r ->
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_value (JsSyntax.value_object l)) ->
       not (JsCommon.ref_has_primitive_base r) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l (JsSyntax.ref_name r) vnew
            (JsSyntax.ref_strict r)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_ref_b_has_not_primitive_base.

Definition historical_red_spec_ref_put_value_ref_c :
       forall (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (vnew : JsSyntax.value) (o : JsSyntax.out),
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_env_loc L) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding L
            (JsSyntax.ref_name r) vnew (JsSyntax.ref_strict r)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_put_value (JsSyntax.resvalue_ref r) vnew) o
  := @JsPrettyRules.red_spec_ref_put_value_ref_c.

Definition historical_red_spec_prim_value_put :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (throw : bool) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_object (JsSyntax.value_prim w)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_value_put_1 w x v throw o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_value_put (JsSyntax.value_prim w) x v
            throw) o
  := @JsPrettyRules.red_spec_prim_value_put.

Definition historical_red_spec_prim_value_put_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (throw : bool) (l : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put_1 JsSyntax.builtin_put_default
            (JsSyntax.value_prim w) l x v throw) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_prim_value_put_1 w x v throw
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_prim_value_put_1.

Definition historical_red_spec_env_record_has_binding :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (E : JsSyntax.env_record),
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding_1 L x E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L x) o
  := @JsPrettyRules.red_spec_env_record_has_binding.

Definition historical_red_spec_env_record_has_binding_1_decl :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (Ed : JsSyntax.decl_env_record) (b : bool),
       @eq bool b
         match
           LibLogic.classicT (JsCommon.decl_env_record_indom Ed x)
           return bool
         with
         | left _ => true
         | right _ => false
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding_1 L x
            (JsSyntax.env_record_decl Ed))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_env_record_has_binding_1_decl.

Definition historical_red_spec_env_record_has_binding_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (pt : JsSyntax.provide_this_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop l x) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding_1 L x
            (JsSyntax.env_record_object l pt)) o
  := @JsPrettyRules.red_spec_env_record_has_binding_1_object.

Definition historical_red_spec_env_record_create_mutable_binding :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (deletable_opt : option bool) (deletable : bool)
         (o : JsSyntax.out) (E : JsSyntax.env_record),
       @eq bool deletable
         (@LibOption.unsome_default bool false deletable_opt) ->
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_1 L x
            deletable E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding L x
            deletable_opt) o
  := @JsPrettyRules.red_spec_env_record_create_mutable_binding.

Definition historical_red_spec_env_record_create_mutable_binding_1_decl_indom :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (deletable : bool) (Ed : JsSyntax.decl_env_record)
         (S' : JsSyntax.state),
       not (JsCommon.decl_env_record_indom Ed x) ->
       @eq JsSyntax.state S'
         (JsCommon.env_record_write_decl_env S L x
            (JsCommon.mutability_of_bool deletable)
            (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_1 L x
            deletable (JsSyntax.env_record_decl Ed))
         (JsSyntax.out_void S')
  := @JsPrettyRules.red_spec_env_record_create_mutable_binding_1_decl_indom.

Definition historical_red_spec_env_record_create_mutable_binding_1_object :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (deletable : bool)
         (l : JsSyntax.object_loc) (pt : JsSyntax.provide_this_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop l x)
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_2 L x
            deletable l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_1 L x
            deletable (JsSyntax.env_record_object l pt)) o
  := @JsPrettyRules.red_spec_env_record_create_mutable_binding_1_object.

Definition historical_red_spec_env_record_create_mutable_binding_obj_2 :
       forall (A : JsSyntax.attributes) (S0 : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (deletable : bool)
         (l : JsSyntax.object_loc) (S : JsSyntax.state)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim JsSyntax.prim_undef) true true deletable)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x
            (JsCommon.descriptor_of_attributes A) JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_3 o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_2 L x
            deletable l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_env_record_create_mutable_binding_obj_2.

Definition historical_red_spec_env_record_create_mutable_binding_obj_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_env_record_create_mutable_binding_3
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)))
         (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_env_record_create_mutable_binding_obj_3.

Definition historical_red_spec_env_record_set_mutable_binding :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out) (E : JsSyntax.env_record),
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding_1 L x v str E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding L x v str) o
  := @JsPrettyRules.red_spec_env_record_set_mutable_binding.

Definition historical_red_spec_env_record_set_mutable_binding_1_decl_mutable :
       forall (v_old : JsSyntax.value) (mu : JsSyntax.mutability)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (str : JsSyntax.strictness_flag)
         (Ed : JsSyntax.decl_env_record) (o : JsSyntax.out),
       JsCommon.decl_env_record_binds Ed x mu v_old ->
       JsCommon.mutability_is_mutable mu ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_returns
            (JsSyntax.out_void
               (JsCommon.env_record_write_decl_env S L x mu v))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding_1 L x v str
            (JsSyntax.env_record_decl Ed)) o
  := @JsPrettyRules.red_spec_env_record_set_mutable_binding_1_decl_mutable.

Definition historical_red_spec_env_record_set_mutable_binding_1_decl_non_mutable :
       forall (v_old : JsSyntax.value) (mu : JsSyntax.mutability)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (str : JsSyntax.strictness_flag)
         (Ed : JsSyntax.decl_env_record) (o : JsSyntax.out),
       JsCommon.decl_env_record_binds Ed x mu v_old ->
       not (JsCommon.mutability_is_mutable mu) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_void str JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding_1 L x v str
            (JsSyntax.env_record_decl Ed)) o
  := @JsPrettyRules.red_spec_env_record_set_mutable_binding_1_decl_non_mutable.

Definition historical_red_spec_env_record_set_mutable_binding_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (str : JsSyntax.strictness_flag)
         (l : JsSyntax.object_loc) (pt : JsSyntax.provide_this_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_put l x v str)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding_1 L x v str
            (JsSyntax.env_record_object l pt)) o
  := @JsPrettyRules.red_spec_env_record_set_mutable_binding_1_object.

Definition historical_red_spec_env_record_get_binding_value :
       forall (E : JsSyntax.env_record) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value_1 L x str E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value L x str) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value.

Definition historical_red_spec_env_record_get_binding_value_1_decl_uninitialized :
       forall (mu : JsSyntax.mutability) (v : JsSyntax.value)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (Ed : JsSyntax.decl_env_record)
         (o : JsSyntax.out),
       JsCommon.decl_env_record_binds Ed x mu v ->
       @eq JsSyntax.mutability mu JsSyntax.mutability_uninitialized_immutable ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst str JsSyntax.native_error_ref
            (JsSyntax.value_prim JsSyntax.prim_undef)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value_1 L x str
            (JsSyntax.env_record_decl Ed)) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value_1_decl_uninitialized.

Definition historical_red_spec_env_record_get_binding_value_1_decl_initialized :
       forall (mu : JsSyntax.mutability) (v : JsSyntax.value)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (Ed : JsSyntax.decl_env_record)
         (o : JsSyntax.out),
       JsCommon.decl_env_record_binds Ed x mu v ->
       not
         (@eq JsSyntax.mutability mu
            JsSyntax.mutability_uninitialized_immutable) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_returns
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value_1 L x str
            (JsSyntax.env_record_decl Ed)) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value_1_decl_initialized.

Definition historical_red_spec_env_record_get_binding_value_1_object :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (l : JsSyntax.object_loc) (pt : JsSyntax.provide_this_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_has_prop l x)
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value_2 x str l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value_1 L x str
            (JsSyntax.env_record_object l pt)) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value_1_object.

Definition historical_red_spec_env_record_get_binding_value_obj_2_false :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (l : JsSyntax.object_loc) (S : JsSyntax.state)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst str JsSyntax.native_error_ref
            (JsSyntax.value_prim JsSyntax.prim_undef)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_env_record_get_binding_value_2 x str l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value_obj_2_false.

Definition historical_red_spec_env_record_get_binding_value_obj_2_true :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (l : JsSyntax.object_loc) (S : JsSyntax.state)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get l x) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_env_record_get_binding_value_2 x str l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_env_record_get_binding_value_obj_2_true.

Definition historical_red_spec_env_record_delete_binding :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (E : JsSyntax.env_record),
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding_1 L x E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding L x) o
  := @JsPrettyRules.red_spec_env_record_delete_binding.

Definition historical_red_spec_env_record_delete_binding_1_decl_indom :
       forall (mu : JsSyntax.mutability) (v : JsSyntax.value)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (Ed : JsSyntax.decl_env_record) (S' : JsSyntax.state)
         (b : bool),
       JsCommon.decl_env_record_binds Ed x mu v ->
       match
         LibLogic.classicT
           (@eq JsSyntax.mutability mu JsSyntax.mutability_deletable)
         return Prop
       with
       | left _ =>
           and
             (@eq JsSyntax.state S'
                (JsCommon.env_record_write S L
                   (JsSyntax.env_record_decl
                      (JsCommon.decl_env_record_rem Ed x))))
             (@eq bool b true)
       | right _ => and (@eq JsSyntax.state S' S) (@eq bool b false)
       end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding_1 L x
            (JsSyntax.env_record_decl Ed))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_env_record_delete_binding_1_decl_indom.

Definition historical_red_spec_env_record_delete_binding_1_decl_not_indom :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (Ed : JsSyntax.decl_env_record),
       not (JsCommon.decl_env_record_indom Ed x) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding_1 L x
            (JsSyntax.env_record_decl Ed))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_env_record_delete_binding_1_decl_not_indom.

Definition historical_red_spec_env_record_delete_binding_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (pt : JsSyntax.provide_this_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete l x JsCommon.throw_false) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_delete_binding_1 L x
            (JsSyntax.env_record_object l pt)) o
  := @JsPrettyRules.red_spec_env_record_delete_binding_1_object.

Definition historical_red_spec_env_record_implicit_this_value :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (o : JsSyntax.out)
         (E : JsSyntax.env_record),
       JsCommon.env_record_binds S L E ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_implicit_this_value_1 L E) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_implicit_this_value L) o
  := @JsPrettyRules.red_spec_env_record_implicit_this_value.

Definition historical_red_spec_env_record_implicit_this_value_1_decl :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (Ed : JsSyntax.decl_env_record),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_implicit_this_value_1 L
            (JsSyntax.env_record_decl Ed))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_env_record_implicit_this_value_1_decl.

Definition historical_red_spec_env_record_implicit_this_value_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (l : JsSyntax.object_loc)
         (pt : bool) (v : JsSyntax.value),
       @eq JsSyntax.value v
         match (pt : bool) return JsSyntax.value with
         | true => JsSyntax.value_object l
         | false => JsSyntax.value_prim JsSyntax.prim_undef
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_implicit_this_value_1 L
            (JsSyntax.env_record_object l pt))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_env_record_implicit_this_value_1_object.

Definition historical_red_spec_env_record_create_immutable_binding :
       forall (Ed : JsSyntax.decl_env_record) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (S' : JsSyntax.state),
       JsCommon.env_record_binds S L (JsSyntax.env_record_decl Ed) ->
       not (JsCommon.decl_env_record_indom Ed x) ->
       @eq JsSyntax.state S'
         (JsCommon.env_record_write_decl_env S L x
            JsSyntax.mutability_uninitialized_immutable
            (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_immutable_binding L x)
         (JsSyntax.out_void S')
  := @JsPrettyRules.red_spec_env_record_create_immutable_binding.

Definition historical_red_spec_env_record_initialize_immutable_binding :
       forall (Ed : JsSyntax.decl_env_record) (v_old : JsSyntax.value)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (S' : JsSyntax.state),
       JsCommon.env_record_binds S L (JsSyntax.env_record_decl Ed) ->
       JsCommon.decl_env_record_binds Ed x
         JsSyntax.mutability_uninitialized_immutable v_old ->
       @eq JsSyntax.state S'
         (JsCommon.env_record_write_decl_env S L x
            JsSyntax.mutability_immutable v) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_initialize_immutable_binding L x v)
         (JsSyntax.out_void S')
  := @JsPrettyRules.red_spec_env_record_initialize_immutable_binding.

Definition historical_red_spec_env_record_create_set_mutable_binding :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (deletable_opt : option bool) (v : JsSyntax.value)
         (str : JsSyntax.strictness_flag) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding L x
            deletable_opt) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding_1 o1 L x
            v str) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding L x
            deletable_opt v str) o
  := @JsPrettyRules.red_spec_env_record_create_set_mutable_binding.

Definition historical_red_spec_env_record_create_set_mutable_binding_1 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding L x v str) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding_1
            (JsSyntax.out_void S) L x v str) o
  := @JsPrettyRules.red_spec_env_record_create_set_mutable_binding_1.

Definition historical_red_spec_entering_eval_code :
       forall (str : bool) (C' : JsSyntax.execution_ctx)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bdirect : bool) (bd : JsSyntax.funcbody)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       @eq bool str
         (LibBool.or (JsSyntaxAux.funcbody_is_strict bd)
            (andb bdirect (JsSyntax.execution_ctx_strict C))) ->
       @eq JsSyntax.execution_ctx C'
         match
           LibLogic.classicT (LibReflect.istrue bdirect)
           return JsSyntax.execution_ctx
         with
         | left _ => C
         | right _ => JsCommon.execution_ctx_initial str
         end ->
       JsPrettyRules.red_expr S C'
         (JsPrettyInterm.spec_entering_eval_code_1 bd K str) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_eval_code bdirect bd K) o
  := @JsPrettyRules.red_spec_entering_eval_code.

Definition historical_red_spec_entering_eval_code_1 :
       forall (str : bool) (lex : list nat) (S' : JsSyntax.state)
         (C' : JsSyntax.execution_ctx) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bd : JsSyntax.funcbody) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       @eq (prod (list nat) JsSyntax.state)
         (@pair (list nat) JsSyntax.state lex S')
         match
           LibLogic.classicT (LibReflect.istrue str)
           return (prod (list nat) JsSyntax.state)
         with
         | left _ =>
             JsCommon.lexical_env_alloc_decl S
               (JsSyntax.execution_ctx_lexical_env C)
         | right _ =>
             @pair JsSyntax.lexical_env JsSyntax.state
               (JsSyntax.execution_ctx_lexical_env C) S
         end ->
       @eq JsSyntax.execution_ctx C'
         match
           LibLogic.classicT (LibReflect.istrue str)
           return JsSyntax.execution_ctx
         with
         | left _ => JsCommon.execution_ctx_with_lex_same C lex
         | right _ => C
         end ->
       JsPrettyRules.red_expr S' C'
         (JsPrettyInterm.spec_binding_inst JsSyntax.codetype_eval
            (@None JsSyntax.object_loc) (JsSyntaxAux.funcbody_prog bd)
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S' C'
         (JsPrettyInterm.spec_entering_eval_code_2 o1 K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_eval_code_1 bd K str) o
  := @JsPrettyRules.red_spec_entering_eval_code_1.

Definition historical_red_spec_entering_eval_code_2 :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (S : JsSyntax.state) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C K o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_entering_eval_code_2 (JsSyntax.out_void S) K) o
  := @JsPrettyRules.red_spec_entering_eval_code_2.

Definition historical_red_spec_entering_func_code :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (vthis : JsSyntax.value)
         (args : list JsSyntax.value) (bd : JsSyntax.funcbody)
         (str : JsSyntax.strictness_flag) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.funcbody)
         JsSyntax.object_code_ S lf (@Some JsSyntax.funcbody bd) ->
       @eq JsSyntax.strictness_flag str (JsSyntaxAux.funcbody_is_strict bd) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_1 lf args bd vthis str K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code lf vthis args K) o
  := @JsPrettyRules.red_spec_entering_func_code.

Definition historical_red_spec_entering_func_code_1_strict :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (bd : JsSyntax.funcbody) (vthis : JsSyntax.value)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_3 lf args true bd vthis K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_1 lf args bd vthis
            JsSyntax.strictness_true K) o
  := @JsPrettyRules.red_spec_entering_func_code_1_strict.

Definition historical_red_spec_entering_func_code_1_null_or_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (bd : JsSyntax.funcbody) (vthis : JsSyntax.value)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       or (@eq JsSyntax.value vthis (JsSyntax.value_prim JsSyntax.prim_null))
         (@eq JsSyntax.value vthis (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_3 lf args false bd
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global)) K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_1 lf args bd vthis
            JsSyntax.strictness_false K) o
  := @JsPrettyRules.red_spec_entering_func_code_1_null_or_undef.

Definition historical_red_spec_entering_func_code_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (bd : JsSyntax.funcbody) (vthis : JsSyntax.value)
         (o1 : JsSyntax.out) (K : JsPrettyInterm.ext_expr)
         (o : JsSyntax.out),
       and
         (not
            (@eq JsSyntax.value vthis
               (JsSyntax.value_prim JsSyntax.prim_null)))
         (and
            (not
               (@eq JsSyntax.value vthis
                  (JsSyntax.value_prim JsSyntax.prim_undef)))
            (not
               (@eq JsSyntax.type (JsCommon.type_of vthis)
                  JsSyntax.type_object))) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_2 lf args bd o1 K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_1 lf args bd vthis
            JsSyntax.strictness_false K) o
  := @JsPrettyRules.red_spec_entering_func_code_1_not_object.

Definition historical_red_spec_entering_func_code_2 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (bd : JsSyntax.funcbody) (vthis : JsSyntax.value)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_3 lf args
            JsSyntax.strictness_false bd vthis K) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_entering_func_code_2 lf args bd
            (JsSyntax.out_ter S (JsSyntax.res_val vthis)) K) o
  := @JsPrettyRules.red_spec_entering_func_code_2.

Definition historical_red_spec_entering_func_code_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (bd : JsSyntax.funcbody) (lthis : JsSyntax.object_loc)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_3 lf args
            JsSyntax.strictness_false bd (JsSyntax.value_object lthis) K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_1 lf args bd
            (JsSyntax.value_object lthis) JsSyntax.strictness_false K) o
  := @JsPrettyRules.red_spec_entering_func_code_1_object.

Definition historical_red_spec_entering_func_code_3 :
       forall (lex' : list nat) (S' : JsSyntax.state)
         (C' : JsSyntax.execution_ctx) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (args : list JsSyntax.value)
         (str : JsSyntax.strictness_flag) (bd : JsSyntax.funcbody)
         (vthis : JsSyntax.value) (lex : JsSyntax.lexical_env)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.lexical_env)
         JsSyntax.object_scope_ S lf (@Some JsSyntax.lexical_env lex) ->
       @eq (prod (list nat) JsSyntax.state)
         (@pair (list nat) JsSyntax.state lex' S')
         (JsCommon.lexical_env_alloc_decl S lex) ->
       @eq JsSyntax.execution_ctx C'
         (JsCommon.execution_ctx_intro_same lex' vthis str) ->
       JsPrettyRules.red_expr S' C'
         (JsPrettyInterm.spec_binding_inst JsSyntax.codetype_func
            (@Some JsSyntax.object_loc lf) (JsSyntaxAux.funcbody_prog bd)
            args) o1 ->
       JsPrettyRules.red_expr S' C'
         (JsPrettyInterm.spec_entering_func_code_4 o1 K) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code_3 lf args str bd vthis K) o
  := @JsPrettyRules.red_spec_entering_func_code_3.

Definition historical_red_spec_entering_func_code_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (K : JsPrettyInterm.ext_expr) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C K o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_entering_func_code_4 (JsSyntax.out_void S) K) o
  := @JsPrettyRules.red_spec_entering_func_code_4.

Definition historical_red_spec_binding_inst_formal_params_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (str : JsSyntax.strictness_flag),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params args L
            (@nil String.string) str) (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_binding_inst_formal_params_empty.

Definition historical_red_spec_binding_inst_formal_params_non_empty :
       forall (v : JsSyntax.value) (args' : list JsSyntax.value)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (xs : list JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (o1 o : JsSyntax.out),
       @eq (prod JsSyntax.value (list JsSyntax.value))
         (@pair JsSyntax.value (list JsSyntax.value) v args')
         match args return (prod JsSyntax.value (list JsSyntax.value)) with
         | nil =>
             @pair JsSyntax.value (list JsSyntax.value)
               (JsSyntax.value_prim JsSyntax.prim_undef)
               (@nil JsSyntax.value)
         | cons v0 args'0 =>
             @pair JsSyntax.value (list JsSyntax.value) v0 args'0
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L x) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_1 args' L x xs str v
            o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params args L
            (@cons JsSyntax.prop_name x xs) str) o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_non_empty.

Definition historical_red_spec_binding_inst_formal_params_1_not_declared :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (xs : list JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (v : JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding L x
            (@None bool)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_2 args L x xs str v
            o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_formal_params_1 args L x xs str v
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_1_not_declared.

Definition historical_red_spec_binding_inst_formal_params_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (xs : list JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_3 args L x xs str v)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_formal_params_2 args L x xs str v
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_2.

Definition historical_red_spec_binding_inst_formal_params_1_declared :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (x : JsSyntax.prop_name) (xs : list JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_3 args L x xs str v)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_formal_params_1 args L x xs str v
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_1_declared.

Definition historical_red_spec_binding_inst_formal_params_3 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (args : list JsSyntax.value)
         (L : JsSyntax.env_loc) (x : JsSyntax.prop_name)
         (xs : list JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding L x v str) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_4 args L xs str o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params_3 args L x xs str v)
         o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_3.

Definition historical_red_spec_binding_inst_formal_params_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (xs : list JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params args L xs str) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_formal_params_4 args L xs str
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_formal_params_4.

Definition historical_red_spec_binding_inst_function_decls_nil :
       forall (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (str : JsSyntax.strictness_flag)
         (bconfig : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls L
            (@nil JsSyntax.funcdecl) str bconfig) (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_binding_inst_function_decls_nil.

Definition historical_red_spec_binding_inst_function_decls_cons :
       forall (str_fd : JsSyntax.strictness_flag) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (bconfig : bool)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.strictness_flag str_fd
         (JsSyntaxAux.funcbody_is_strict (JsSyntax.funcdecl_body fd)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object
            (JsSyntax.funcdecl_parameters fd) (JsSyntax.funcdecl_body fd)
            (JsSyntax.execution_ctx_variable_env C) str_fd) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_1 L fd fds str
            bconfig o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls L
            (@cons JsSyntax.funcdecl fd fds) str bconfig) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_cons.

Definition historical_red_spec_binding_inst_function_decls_1 :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (bconfig : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L
            (JsSyntax.funcdecl_name fd)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_2 L fd fds str fo
            bconfig o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_1 L fd fds str
            bconfig
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object fo))))
         o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_1.

Definition historical_red_spec_binding_inst_function_decls_2_false :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (bconfig : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_mutable_binding L
            (JsSyntax.funcdecl_name fd) (@Some bool bconfig)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_4 L fd fds str fo
            bconfig o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_2 L fd fds str fo
            bconfig
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_2_false.

Definition historical_red_spec_binding_inst_function_decls_2_true_global :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (bconfig : bool) (y1 : JsSyntax.specret JsSyntax.full_descriptor)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global)
            (JsSyntax.funcdecl_name fd)) y1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_3 fd fds str fo
            bconfig y1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_2
            JsSyntax.env_loc_global_env_record fd fds str fo bconfig
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_2_true_global.

Definition historical_red_spec_binding_inst_function_decls_3_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (bconfig : bool) (A : JsSyntax.attributes)
         (Anew : JsSyntax.attributes_data) (o1 o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) true ->
       @eq JsSyntax.attributes_data Anew
         (JsSyntax.attributes_data_intro
            (JsSyntax.value_prim JsSyntax.prim_undef) true true bconfig) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_global)
            (JsSyntax.funcdecl_name fd)
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of Anew)) true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_4
            JsSyntax.env_loc_global_env_record fd fds str fo bconfig o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_3 fd fds str fo
            bconfig
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_3_true.

Definition historical_red_spec_binding_inst_function_decls_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (fd : JsSyntax.funcdecl)
         (fds : list JsSyntax.funcdecl) (str : JsSyntax.strictness_flag)
         (fo : JsSyntax.object_loc) (bconfig : bool)
         (rv : JsSyntax.resvalue) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_5 L fd fds str fo
            bconfig) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_4 L fd fds str fo
            bconfig (JsSyntax.out_ter S (JsSyntax.res_normal rv))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_4.

Definition historical_red_spec_binding_inst_function_decls_3_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (bconfig : bool)
         (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_3a fd fds str fo
            bconfig (JsSyntax.full_descriptor_some A)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_3 fd fds str fo
            bconfig
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_3_false.

Definition historical_red_spec_binding_inst_function_decls_3a_type_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (bconfig : bool)
         (o : JsSyntax.out),
       or
         (JsCommon.descriptor_is_accessor
            (JsCommon.descriptor_of_attributes A))
         (or (@eq bool (JsCommon.attributes_writable A) false)
            (@eq bool (JsCommon.attributes_enumerable A) false)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_3a fd fds str fo
            bconfig (JsSyntax.full_descriptor_some A)) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_3a_type_error.

Definition historical_red_spec_binding_inst_function_decls_3a_no_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (bconfig : bool)
         (o : JsSyntax.out),
       not
         (or
            (JsCommon.descriptor_is_accessor
               (JsCommon.descriptor_of_attributes A))
            (or (@eq bool (JsCommon.attributes_writable A) false)
               (@eq bool (JsCommon.attributes_enumerable A) false))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_5
            JsSyntax.env_loc_global_env_record fd fds str fo bconfig) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_3a fd fds str fo
            bconfig (JsSyntax.full_descriptor_some A)) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_3a_no_error.

Definition historical_red_spec_binding_inst_function_decls_2_true :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (fd : JsSyntax.funcdecl)
         (fds : list JsSyntax.funcdecl) (str : JsSyntax.strictness_flag)
         (fo : JsSyntax.object_loc) (bconfig : bool)
         (o : JsSyntax.out),
       not (@eq JsSyntax.env_loc L JsSyntax.env_loc_global_env_record) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_5 L fd fds str fo
            bconfig) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_2 L fd fds str fo
            bconfig
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_2_true.

Definition historical_red_spec_binding_inst_function_decls_5 :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (fd : JsSyntax.funcdecl) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (fo : JsSyntax.object_loc)
         (bconfig : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_set_mutable_binding L
            (JsSyntax.funcdecl_name fd) (JsSyntax.value_object fo) str) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_6 L fds str bconfig
            o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls_5 L fd fds str fo
            bconfig) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_5.

Definition historical_red_spec_binding_inst_function_decls_6 :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (fds : list JsSyntax.funcdecl)
         (str : JsSyntax.strictness_flag) (bconfig : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls L fds str bconfig)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_function_decls_6 L fds str bconfig
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_function_decls_6.

Definition historical_red_spec_binding_inst_arg_obj :
       forall (str : JsSyntax.strictness_flag) (o1 : JsSyntax.out)
         (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (lf : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object lf xs args
            (JsSyntax.execution_ctx_variable_env C) str) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_arg_obj_1 L str o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_arg_obj lf xs args L str) o
  := @JsPrettyRules.red_spec_binding_inst_arg_obj.

Definition historical_red_spec_binding_inst_arg_obj_1_strict :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (largs : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_immutable_binding L
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_arg_obj_2 L largs o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_arg_obj_1 L true
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_object largs)))) o
  := @JsPrettyRules.red_spec_binding_inst_arg_obj_1_strict.

Definition historical_red_spec_binding_inst_arg_obj_2 :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (largs : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_initialize_immutable_binding L
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))
            (JsSyntax.value_object largs)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_arg_obj_2 L largs
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_arg_obj_2.

Definition historical_red_spec_binding_inst_arg_obj_1_not_strict :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (largs : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding L
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))
            (@None bool) largs false) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_arg_obj_1 L false
            (JsSyntax.out_ter S (JsSyntax.res_val largs))) o
  := @JsPrettyRules.red_spec_binding_inst_arg_obj_1_not_strict.

Definition historical_red_spec_binding_inst_var_decls_nil :
       forall (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (bconfig : bool)
         (str : JsSyntax.strictness_flag),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls L
            (@nil String.string) bconfig str) (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_binding_inst_var_decls_nil.

Definition historical_red_spec_binding_inst_var_decls_cons :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vd : JsSyntax.prop_name) (vds : list String.string)
         (bconfig : bool) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L vd) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls_1 L vd vds bconfig str
            o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls L
            (@cons JsSyntax.prop_name vd vds) bconfig str) o
  := @JsPrettyRules.red_spec_binding_inst_var_decls_cons.

Definition historical_red_spec_binding_inst_var_decls_1_true :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (vd : String.string)
         (vds : list String.string) (bconfig : bool)
         (str : JsSyntax.strictness_flag) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls L vds bconfig str) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_var_decls_1 L vd vds bconfig str
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_binding_inst_var_decls_1_true.

Definition historical_red_spec_binding_inst_var_decls_1_false :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vd : JsSyntax.prop_name) (vds : list String.string)
         (bconfig : bool) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_create_set_mutable_binding L vd
            (@Some bool bconfig) (JsSyntax.value_prim JsSyntax.prim_undef)
            str) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls_2 L vds bconfig str o1)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_var_decls_1 L vd vds bconfig str
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_binding_inst_var_decls_1_false.

Definition historical_red_spec_binding_inst_var_decls_2 :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (vds : list String.string)
         (bconfig : bool) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls L vds bconfig str) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_var_decls_2 L vds bconfig str
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_var_decls_2.

Definition historical_red_spec_binding_inst :
       forall (L : JsSyntax.env_loc) (Ls : list JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ct : JsSyntax.codetype) (olf : option JsSyntax.object_loc)
         (code : JsSyntax.prog) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       @eq JsSyntax.lexical_env (JsSyntax.execution_ctx_variable_env C)
         (@cons JsSyntax.env_loc L Ls) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_1 ct olf code args L) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst ct olf code args) o
  := @JsPrettyRules.red_spec_binding_inst.

Definition historical_red_spec_binding_inst_1_function :
       forall (o1 : JsSyntax.out) (xs : list JsSyntax.prop_name)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (code : JsSyntax.prog)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       @JsCommon.object_method (option (list String.string))
         JsSyntax.object_formal_parameters_ S lf
         (@Some (list JsSyntax.prop_name) xs) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_formal_params args L xs
            (JsSyntaxAux.prog_intro_strictness code)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_2 JsSyntax.codetype_func lf code
            xs args L o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_1 JsSyntax.codetype_func
            (@Some JsSyntax.object_loc lf) code args L) o
  := @JsPrettyRules.red_spec_binding_inst_1_function.

Definition historical_red_spec_binding_inst_2 :
       forall (S0 : JsSyntax.state) (xs : list JsSyntax.prop_name)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (code : JsSyntax.prog)
         (args : list JsSyntax.value) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_3 JsSyntax.codetype_func
            (@Some JsSyntax.object_loc lf) code xs args L) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_2 JsSyntax.codetype_func lf code
            xs args L (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_2.

Definition historical_red_spec_binding_inst_1_not_function :
       forall (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (ct : JsSyntax.codetype)
         (code : JsSyntax.prog) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       not (@eq JsSyntax.codetype ct JsSyntax.codetype_func) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_3 ct (@None JsSyntax.object_loc)
            code (@nil String.string) args L) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_1 ct (@None JsSyntax.object_loc)
            code args L) o
  := @JsPrettyRules.red_spec_binding_inst_1_not_function.

Definition historical_red_spec_binding_inst_3 :
       forall (bconfig : bool) (L : JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ct : JsSyntax.codetype) (olf : option JsSyntax.object_loc)
         (code : JsSyntax.prog) (fds : list JsSyntax.funcdecl)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (o1 o : JsSyntax.out),
       @eq bool bconfig
         match
           LibLogic.classicT
             (@eq JsSyntax.codetype ct JsSyntax.codetype_eval)
           return bool
         with
         | left _ => true
         | right _ => false
         end ->
       @eq (list JsSyntax.funcdecl) fds (JsCommon.prog_funcdecl code) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_function_decls L fds
            (JsSyntaxAux.prog_intro_strictness code) bconfig) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_4 ct olf code xs args bconfig L o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_3 ct olf code xs args L) o
  := @JsPrettyRules.red_spec_binding_inst_3.

Definition historical_red_spec_binding_inst_4 :
       forall (bconfig : bool) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ct : JsSyntax.codetype) (olf : option JsSyntax.object_loc)
         (code : JsSyntax.prog) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_5 ct olf code xs args bconfig L) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_4 ct olf code xs args bconfig L
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_4.

Definition historical_red_spec_binding_inst_5 :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ct : JsSyntax.codetype) (olf : option JsSyntax.object_loc)
         (code : JsSyntax.prog) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (bconfig : bool)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_6 ct olf code xs args bconfig L o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_5 ct olf code xs args bconfig L) o
  := @JsPrettyRules.red_spec_binding_inst_5.

Definition historical_red_spec_binding_inst_6_arguments :
       forall (o1 : JsSyntax.out) (L : JsSyntax.env_loc)
         (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf : JsSyntax.object_loc) (code : JsSyntax.prog)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (bconfig : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_arg_obj lf xs args L
            (JsSyntaxAux.prog_intro_strictness code)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_7 code bconfig L o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_6 JsSyntax.codetype_func
            (@Some JsSyntax.object_loc lf) code xs args bconfig L
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_binding_inst_6_arguments.

Definition historical_red_spec_binding_inst_7 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (code : JsSyntax.prog) (bconfig : bool) (L : JsSyntax.env_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_8 code bconfig L) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_7 code bconfig L
            (JsSyntax.out_void S)) o
  := @JsPrettyRules.red_spec_binding_inst_7.

Definition historical_red_spec_binding_inst_6_no_arguments :
       forall (L : JsSyntax.env_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (ct : JsSyntax.codetype)
         (olf : option JsSyntax.object_loc) (code : JsSyntax.prog)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (bconfig bdefined : bool) (o : JsSyntax.out),
       not
         (and (@eq JsSyntax.codetype ct JsSyntax.codetype_func)
            (@eq bool bdefined false)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_8 code bconfig L) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_6 ct olf code xs args bconfig L
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool bdefined))))) o
  := @JsPrettyRules.red_spec_binding_inst_6_no_arguments.

Definition historical_red_spec_binding_inst_8 :
       forall (S0 : JsSyntax.state) (L : JsSyntax.env_loc)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (code : JsSyntax.prog) (bconfig : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_binding_inst_var_decls L
            (JsCommon.prog_vardecl code) bconfig
            (JsSyntaxAux.prog_intro_strictness code)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_binding_inst_8 code bconfig L) o
  := @JsPrettyRules.red_spec_binding_inst_8.

Definition historical_red_spec_make_arg_getter :
       forall (xbd : String.string) (bd : JsSyntax.funcbody)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (X : JsSyntax.lexical_env)
         (o : JsSyntax.out),
       @eq String.string xbd
         (String.append
            (String.String
               (Ascii.Ascii false true false false true true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false true false false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false true true true false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false false false false false
                                    true false false) String.EmptyString)))))))
            (String.append x
               (String.String
                  (Ascii.Ascii true true false true true true false false)
                  String.EmptyString))) ->
       @eq JsSyntax.funcbody bd
         (JsSyntax.funcbody_intro
            (JsSyntax.prog_intro true
               (@cons JsSyntax.element
                  (JsSyntax.element_stat
                     (JsSyntax.stat_return
                        (@Some JsSyntax.expr (JsSyntax.expr_identifier x))))
                  (@nil JsSyntax.element))) xbd) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object
            (@nil String.string) bd X true) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_make_arg_getter x X) o
  := @JsPrettyRules.red_spec_make_arg_getter.

Definition historical_red_spec_make_arg_setter :
       forall (xparam xbd : String.string) (bd : JsSyntax.funcbody)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (X : JsSyntax.lexical_env)
         (o : JsSyntax.out),
       @eq String.string xparam
         (String.append x
            (String.String
               (Ascii.Ascii true true true true true false true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false true false false true true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false) String.EmptyString))))) ->
       @eq String.string xbd
         (String.append x
            (String.append
               (String.String
                  (Ascii.Ascii false false false false false true false false)
                  (String.String
                     (Ascii.Ascii true false true true true true false false)
                     (String.String
                        (Ascii.Ascii false false false false false true false
                           false) String.EmptyString)))
               (String.append xparam
                  (String.String
                     (Ascii.Ascii true true false true true true false false)
                     String.EmptyString)))) ->
       @eq JsSyntax.funcbody bd
         (JsSyntax.funcbody_intro
            (JsSyntax.prog_intro true
               (@cons JsSyntax.element
                  (JsSyntax.element_stat
                     (JsSyntax.stat_expr
                        (JsSyntax.expr_assign (JsSyntax.expr_identifier x)
                           (@None JsSyntax.binary_op)
                           (JsSyntax.expr_identifier xparam))))
                  (@nil JsSyntax.element))) xbd) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object
            (@cons String.string xparam (@nil String.string)) bd X true) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_make_arg_setter x X) o
  := @JsPrettyRules.red_spec_make_arg_setter.

Definition historical_red_spec_object_get_args_obj :
       forall (lmap : JsSyntax.object_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (vthis : JsSyntax.value)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_parameter_map_ S l (@Some JsSyntax.object_loc lmap) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop lmap x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_get_1 vthis l x lmap y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_args_obj
            vthis l x) o
  := @JsPrettyRules.red_spec_object_get_args_obj.

Definition historical_red_spec_object_get_args_obj_1_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (lmap : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_function
            vthis l x) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_get_1 vthis l x lmap
            (@JsSyntax.ret JsSyntax.full_descriptor S0
               JsSyntax.full_descriptor_undef)) o
  := @JsPrettyRules.red_spec_object_get_args_obj_1_undef.

Definition historical_red_spec_object_get_args_obj_1_attrs :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (lmap : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (o : JsSyntax.out),
       JsPrettyRules.red_expr S0 C (JsPrettyInterm.spec_object_get lmap x) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_get_1 vthis l x lmap
            (@JsSyntax.ret JsSyntax.full_descriptor S0
               (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_object_get_args_obj_1_attrs.

Definition historical_red_spec_object_define_own_prop_args_obj :
       forall (lmap : JsSyntax.object_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (Desc : JsSyntax.descriptor)
         (throw : bool) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_parameter_map_ S l (@Some JsSyntax.object_loc lmap) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop lmap x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_1 l x Desc throw lmap
            y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_args_obj l x Desc throw) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj.

Definition historical_red_spec_object_define_own_prop_args_obj_1 :
       forall (o1 : JsSyntax.out) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (Desc : JsSyntax.descriptor)
         (throw : bool) (lmap : JsSyntax.object_loc)
         (Dmap : JsSyntax.full_descriptor) (o : JsSyntax.out),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_define_own_prop_1
            JsSyntax.builtin_define_own_prop_default l x Desc false) o1 ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            Dmap o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_1 l x Desc throw lmap
            (@JsSyntax.ret JsSyntax.full_descriptor S0 Dmap)) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_1.

Definition historical_red_spec_object_define_own_prop_args_obj_2_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (Dmap : JsSyntax.full_descriptor)
         (S' : JsSyntax.state) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop_reject throw) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            Dmap
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_2_false.

Definition historical_red_spec_object_define_own_prop_args_obj_2_true_acc :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (Desc : JsSyntax.descriptor)
         (throw : bool) (lmap : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       JsCommon.descriptor_is_accessor Desc ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_delete lmap x false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_args_obj_define_own_prop_5 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            (JsSyntax.full_descriptor_some A)
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_2_true_acc.

Definition historical_red_spec_object_define_own_prop_args_obj_2_true_not_acc_some :
       forall (v : JsSyntax.value) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (A : JsSyntax.attributes)
         (S' : JsSyntax.state) (o : JsSyntax.out),
       not (JsCommon.descriptor_is_accessor Desc) ->
       @eq (option JsSyntax.value) (JsSyntax.descriptor_value Desc)
         (@Some JsSyntax.value v) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_put lmap x v throw) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_args_obj_define_own_prop_3 l x Desc throw lmap
            o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            (JsSyntax.full_descriptor_some A)
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_2_true_not_acc_some.

Definition historical_red_spec_object_define_own_prop_args_obj_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_args_obj_define_own_prop_4 l x Desc throw lmap)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_3 l x Desc throw lmap
            (JsSyntax.out_void S')) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_3.

Definition historical_red_spec_object_define_own_prop_args_obj_2_true_not_acc_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (A : JsSyntax.attributes)
         (S' : JsSyntax.state) (o : JsSyntax.out),
       not (JsCommon.descriptor_is_accessor Desc) ->
       @eq (option JsSyntax.value) (JsSyntax.descriptor_value Desc)
         (@None JsSyntax.value) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_args_obj_define_own_prop_4 l x Desc throw lmap)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            (JsSyntax.full_descriptor_some A)
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_2_true_not_acc_none.

Definition historical_red_spec_object_define_own_prop_args_obj_4_false :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (Desc : JsSyntax.descriptor)
         (throw : bool) (lmap : JsSyntax.object_loc)
         (o : JsSyntax.out),
       @eq (option bool) (JsSyntax.descriptor_writable Desc)
         (@Some bool false) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete lmap x false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_5 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_4 l x Desc throw lmap)
         o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_4_false.

Definition historical_red_spec_object_define_own_prop_args_obj_5 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (S' : JsSyntax.state) (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         JsPrettyInterm.spec_args_obj_define_own_prop_6 o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_5
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_5.

Definition historical_red_spec_object_define_own_prop_args_obj_4_not_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (o : JsSyntax.out),
       not
         (@eq (option bool) (JsSyntax.descriptor_writable Desc)
            (@Some bool false)) ->
       JsPrettyRules.red_expr S C
         JsPrettyInterm.spec_args_obj_define_own_prop_6 o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_4 l x Desc throw lmap)
         o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_4_not_false.

Definition historical_red_spec_object_define_own_prop_args_obj_2_true_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Desc : JsSyntax.descriptor) (throw : bool)
         (lmap : JsSyntax.object_loc) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         JsPrettyInterm.spec_args_obj_define_own_prop_6 o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_define_own_prop_2 l x Desc throw lmap
            JsSyntax.full_descriptor_undef
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_2_true_undef.

Definition historical_red_spec_object_define_own_prop_args_obj_6 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S C
         JsPrettyInterm.spec_args_obj_define_own_prop_6
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_object_define_own_prop_args_obj_6.

Definition historical_red_spec_object_delete_args_obj :
       forall (lmap : JsSyntax.object_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (throw : bool) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_parameter_map_ S l (@Some JsSyntax.object_loc lmap) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop lmap x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_delete_1 l x throw lmap y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete_1
            JsSyntax.builtin_delete_args_obj l x throw) o
  := @JsPrettyRules.red_spec_object_delete_args_obj.

Definition historical_red_spec_object_delete_args_obj_1 :
       forall (o1 : JsSyntax.out) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (throw : bool) (lmap : JsSyntax.object_loc)
         (D : JsSyntax.full_descriptor) (o : JsSyntax.out),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_object_delete_1 JsSyntax.builtin_delete_default
            l x throw) o1 ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_args_obj_delete_2 l x throw lmap D o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_delete_1 l x throw lmap
            (@JsSyntax.ret JsSyntax.full_descriptor S0 D)) o
  := @JsPrettyRules.red_spec_object_delete_args_obj_1.

Definition historical_red_spec_object_delete_args_obj_2_if :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (throw : bool) (lmap : JsSyntax.object_loc)
         (A : JsSyntax.attributes) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_delete lmap x false) o1 ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_args_obj_delete_3 o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_delete_2 l x throw lmap
            (JsSyntax.full_descriptor_some A)
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true))))) o
  := @JsPrettyRules.red_spec_object_delete_args_obj_2_if.

Definition historical_red_spec_object_delete_args_obj_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (S' : JsSyntax.state) (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_args_obj_delete_4 true) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_delete_3
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_object_delete_args_obj_3.

Definition historical_red_spec_object_delete_args_obj_2_else :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (throw : bool) (lmap : JsSyntax.object_loc)
         (D : JsSyntax.full_descriptor) (S' : JsSyntax.state)
         (b : bool) (o : JsSyntax.out),
       or (@eq bool b false)
         (@eq JsSyntax.full_descriptor D JsSyntax.full_descriptor_undef) ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_args_obj_delete_4 b)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_args_obj_delete_2 l x throw lmap D
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_object_delete_args_obj_2_else.

Definition historical_red_spec_object_delete_args_obj_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx) (b : bool),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_args_obj_delete_4 b)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_object_delete_args_obj_4.

Definition historical_red_spec_arguments_object_map :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_1 l xs args X str o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map l xs args X str) o
  := @JsPrettyRules.red_spec_arguments_object_map.

Definition historical_red_spec_arguments_object_map_1 :
       forall (S' S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            (@nil String.string)
            (BinInt.Z.sub
               (LibInt.my_Z_of_nat (@LibList.length JsSyntax.value args))
               (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_1 l xs args X str
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_object lmap)))) o
  := @JsPrettyRules.red_spec_arguments_object_map_1.

Definition historical_red_spec_arguments_object_map_2_negative :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (k : BinNums.Z)
         (o : JsSyntax.out),
       @LibOrder.lt BinNums.Z
         (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) k
         (LibInt.my_Z_of_nat O) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_8 l lmap xsmap) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            xsmap k) o
  := @JsPrettyRules.red_spec_arguments_object_map_2_negative.

Definition historical_red_spec_arguments_object_map_2_positive :
       forall (A : JsSyntax.attributes) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (k : BinNums.Z)
         (v : JsSyntax.value) (o : JsSyntax.out),
       @LibListZ.ZNth JsSyntax.value k args v ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true v)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (JsPreliminary.convert_prim_to_string
               (JsSyntax.prim_number (JsNumber.of_int k)))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_3 l xs args X str lmap
            xsmap k o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            xsmap k) o
  := @JsPrettyRules.red_spec_arguments_object_map_2_positive.

Definition historical_red_spec_arguments_object_map_3_next :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (k : BinNums.Z)
         (S' : JsSyntax.state) (b : bool) (o : JsSyntax.out),
       @LibOrder.ge BinNums.Z
         (@LibOrder.ge_from_le BinNums.Z LibInt.le_int_inst) k
         (LibInt.my_Z_of_nat (@LibList.length JsSyntax.prop_name xs)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            xsmap (BinInt.Z.sub k (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_3 l xs args X str lmap
            xsmap k
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_arguments_object_map_3_next.

Definition historical_red_spec_arguments_object_map_3_cont_next :
       forall (x : JsSyntax.prop_name) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (lmap : JsSyntax.object_loc) (xsmap : list JsSyntax.prop_name)
         (k : BinNums.Z) (S' : JsSyntax.state) (b : bool)
         (o : JsSyntax.out),
       @LibListZ.ZNth JsSyntax.prop_name k xs x ->
       or (@eq JsSyntax.strictness_flag str true)
         (@LibList.Mem JsSyntax.prop_name x xsmap) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            xsmap (BinInt.Z.sub k (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_3 l xs args X str lmap
            xsmap k
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_arguments_object_map_3_cont_next.

Definition historical_red_spec_arguments_object_map_3_cont_cont :
       forall (x : JsSyntax.prop_name) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (lmap : JsSyntax.object_loc) (xsmap : list JsSyntax.prop_name)
         (k : BinNums.Z) (S' : JsSyntax.state) (b : bool)
         (o : JsSyntax.out),
       @LibListZ.ZNth JsSyntax.prop_name k xs x ->
       and (@eq JsSyntax.strictness_flag str false)
         (not (@LibList.Mem JsSyntax.prop_name x xsmap)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_4 l xs args X str lmap
            xsmap k x) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_3 l xs args X str lmap
            xsmap k
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_arguments_object_map_3_cont_cont.

Definition historical_red_spec_arguments_object_map_4 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (lmap : JsSyntax.object_loc) (xsmap : list JsSyntax.prop_name)
         (k : BinNums.Z) (x : JsSyntax.prop_name) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_make_arg_getter x X)
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_5 l xs args X str lmap
            (@cons JsSyntax.prop_name x xsmap) k x o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_4 l xs args X str lmap
            xsmap k x) o
  := @JsPrettyRules.red_spec_arguments_object_map_4.

Definition historical_red_spec_arguments_object_map_5 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (lmap : JsSyntax.object_loc) (xsmap : list String.string)
         (k : BinNums.Z) (x : JsSyntax.prop_name) (S' : JsSyntax.state)
         (lgetter : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_make_arg_setter x X)
         o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_6 l xs args X str lmap
            xsmap k lgetter o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_5 l xs args X str lmap
            xsmap k x
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_object lgetter)))) o
  := @JsPrettyRules.red_spec_arguments_object_map_5.

Definition historical_red_spec_arguments_object_map_6 :
       forall (A : JsSyntax.attributes) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (k : BinNums.Z)
         (lgetter : JsSyntax.object_loc) (S' : JsSyntax.state)
         (lsetter : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro
               (JsSyntax.value_object lgetter)
               (JsSyntax.value_object lsetter) false true)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop lmap
            (JsPreliminary.convert_prim_to_string
               (JsSyntax.prim_number (JsNumber.of_int k)))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_7 l xs args X str lmap
            xsmap k o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_6 l xs args X str lmap
            xsmap k lgetter
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_object lsetter)))) o
  := @JsPrettyRules.red_spec_arguments_object_map_6.

Definition historical_red_spec_arguments_object_map_7 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (args : list JsSyntax.value) (X : JsSyntax.lexical_env)
         (str : JsSyntax.strictness_flag) (lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (k : BinNums.Z)
         (S' : JsSyntax.state) (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map_2 l xs args X str lmap
            xsmap (BinInt.Z.sub k (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_7 l xs args X str lmap
            xsmap k
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_arguments_object_map_7.

Definition historical_red_spec_arguments_object_map_8_cons :
       forall (O O' : JsSyntax.object) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l lmap : JsSyntax.object_loc)
         (xsmap : list String.string) (S' : JsSyntax.state),
       not (@eq (list String.string) xsmap (@nil String.string)) ->
       JsCommon.object_binds S l O ->
       @eq JsSyntax.object O'
         (JsSyntaxAux.object_for_args_object O lmap
            JsSyntax.builtin_get_args_obj
            JsSyntax.builtin_get_own_prop_args_obj
            JsSyntax.builtin_define_own_prop_args_obj
            JsSyntax.builtin_delete_args_obj) ->
       @eq JsSyntax.state S' (JsCommon.object_write S l O') ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_8 l lmap xsmap)
         (JsSyntax.out_void S')
  := @JsPrettyRules.red_spec_arguments_object_map_8_cons.

Definition historical_red_spec_arguments_object_map_8_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lmap : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_arguments_object_map_8 l lmap
            (@nil String.string)) (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_arguments_object_map_8_nil.

Definition historical_red_spec_create_arguments_object :
       forall (O : JsSyntax.object) (l : JsSyntax.object_loc)
         (S' : JsSyntax.state) (A : JsSyntax.attributes)
         (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (lf : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (o : JsSyntax.out),
       @eq JsSyntax.object O
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_object_proto))
            (String.String
               (Ascii.Ascii true false false false false false true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int
                        (LibInt.my_Z_of_nat
                           (@LibList.length JsSyntax.value args))))) true
               false true)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_create_arguments_object_1 lf xs args X str l o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object lf xs args X str) o
  := @JsPrettyRules.red_spec_create_arguments_object.

Definition historical_red_spec_create_arguments_object_1 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (lf : JsSyntax.object_loc)
         (xs : list JsSyntax.prop_name) (args : list JsSyntax.value)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (l : JsSyntax.object_loc) (S' : JsSyntax.state)
         (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_arguments_object_map l xs args X str) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_create_arguments_object_2 lf str l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object_1 lf xs args X str l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_create_arguments_object_1.

Definition historical_red_spec_create_arguments_object_2_non_strict :
       forall (A : JsSyntax.attributes) (o1 : JsSyntax.out)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lf l : JsSyntax.object_loc) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro (JsSyntax.value_object lf) true
               false true)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_create_arguments_object_4 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object_2 lf false l
            (JsSyntax.out_void S')) o
  := @JsPrettyRules.red_spec_create_arguments_object_2_non_strict.

Definition historical_red_spec_create_arguments_object_2_strict :
       forall (vthrower : JsSyntax.value) (A : JsSyntax.attributes)
         (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (lf l : JsSyntax.object_loc)
         (S' : JsSyntax.state) (o : JsSyntax.out),
       @eq JsSyntax.value vthrower
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_throw_type_error)) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro vthrower vthrower false false)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_create_arguments_object_3 l vthrower A o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object_2 lf true l
            (JsSyntax.out_void S')) o
  := @JsPrettyRules.red_spec_create_arguments_object_2_strict.

Definition historical_red_spec_create_arguments_object_3 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (vthrower : JsSyntax.value) (A : JsSyntax.attributes)
         (S' : JsSyntax.state) (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_create_arguments_object_4 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object_3 l vthrower A
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_create_arguments_object_3.

Definition historical_red_spec_create_arguments_object_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (S' : JsSyntax.state)
         (b : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_arguments_object_4 l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_create_arguments_object_4.

Definition historical_red_spec_creating_function_object_proto :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_proto_1 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_proto l) o
  := @JsPrettyRules.red_spec_creating_function_object_proto.

Definition historical_red_spec_creating_function_object_proto_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lproto : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       let A :=
         JsSyntax.attributes_data_intro (JsSyntax.value_object l) true false
           true in
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop lproto
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true false false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii true true false false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii false false true false
                                          true true true false)
                                       (String.String
                                          (Ascii.Ascii true true true true
                                             false true true false)
                                          (String.String
                                             (Ascii.Ascii false true false
                                                false true true true false)
                                             String.EmptyString)))))))))))
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of A)) false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_proto_2 l lproto o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_proto_1 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_object lproto)))) o
  := @JsPrettyRules.red_spec_creating_function_object_proto_1.

Definition historical_red_spec_creating_function_object_proto_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lproto : JsSyntax.object_loc) (b : bool)
         (o : JsSyntax.out),
       let A :=
         JsSyntax.attributes_data_intro (JsSyntax.value_object lproto) true
           false false in
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii false false false false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false true true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false true false
                                          false true true false)
                                       String.EmptyString)))))))))
            (JsCommon.descriptor_of_attributes
               (JsSyntax.attributes_data_of A)) false) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_proto_2 l lproto
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_creating_function_object_proto_2.

Definition historical_red_spec_creating_function_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (S' : JsSyntax.state) (O O1 O2 O3 : JsSyntax.object)
         (A : JsSyntax.attributes) (l : JsSyntax.object_loc)
         (names : list String.string) (bd : JsSyntax.funcbody)
         (X : JsSyntax.lexical_env) (str : JsSyntax.strictness_flag)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.object O
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_function_proto))
            (String.String
               (Ascii.Ascii false true true false false false true false)
               (String.String
                  (Ascii.Ascii true false true false true true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii true false false true false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true true true false
                                       true true false) String.EmptyString))))))))) ->
       @eq JsSyntax.object O1
         (JsSyntaxAux.object_with_get O JsSyntax.builtin_get_function) ->
       @eq JsSyntax.object O2
         (JsSyntaxAux.object_with_invokation O1
            (@Some JsSyntax.construct JsSyntax.construct_default)
            (@Some JsSyntax.call JsSyntax.call_default)
            (@Some JsSyntax.builtin_has_instance
               JsSyntax.builtin_has_instance_function)) ->
       @eq JsSyntax.object O3
         (JsSyntaxAux.object_with_details O2 (@Some JsSyntax.lexical_env X)
            (@Some (list String.string) names) (@Some JsSyntax.funcbody bd)
            (@None JsSyntax.object_loc) (@None JsSyntax.value)
            (@None (list JsSyntax.value)) (@None JsSyntax.object_loc)) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O3) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int
                        (LibInt.my_Z_of_nat
                           (@LibList.length String.string names))))) false
               false false)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_creating_function_object_1 str l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object names bd X str) o
  := @JsPrettyRules.red_spec_creating_function_object.

Definition historical_red_spec_creating_function_object_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (str : JsSyntax.strictness_flag) (l : JsSyntax.object_loc)
         (b : bool) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_proto l) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_2 str l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_1 str l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_creating_function_object_1.

Definition historical_red_spec_creating_function_object_2_not_strict :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_2 false l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_creating_function_object_2_not_strict.

Definition historical_red_spec_creating_function_object_2_strict :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthrower : JsSyntax.value) (A : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (b : bool) (o1 o : JsSyntax.out),
       @eq JsSyntax.value vthrower
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_throw_type_error)) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro vthrower vthrower false false)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_3 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_2 true l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_creating_function_object_2_strict.

Definition historical_red_spec_creating_function_object_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthrower : JsSyntax.value) (A : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (b : bool) (o1 o : JsSyntax.out),
       @eq JsSyntax.value vthrower
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_throw_type_error)) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro vthrower vthrower false false)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object_4 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_3 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_creating_function_object_3.

Definition historical_red_spec_creating_function_object_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_creating_function_object_4 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_creating_function_object_4.

Definition historical_red_spec_call_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (this : JsSyntax.value)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_default l this args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_1 JsSyntax.call_default l this args) o
  := @JsPrettyRules.red_spec_call_1_default.

Definition historical_red_spec_call_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (this : JsSyntax.value)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_func_code l this args
            (JsPrettyInterm.spec_call_default_1 l)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_default l this args) o
  := @JsPrettyRules.red_spec_call_default.

Definition historical_red_spec_call_default_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (bdo : option JsSyntax.funcbody)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.funcbody)
         JsSyntax.object_code_ S l bdo ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_default_2 bdo) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_default_1 l) o
  := @JsPrettyRules.red_spec_call_default_1.

Definition historical_red_spec_call_default_2_body :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bd : JsSyntax.funcbody) (o1 o : JsSyntax.out),
       not (JsSyntaxAux.funcbody_empty bd) ->
       JsPrettyRules.red_prog S C
         (JsPrettyInterm.prog_basic (JsSyntaxAux.funcbody_prog bd)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_default_3 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_default_2 (@Some JsSyntax.funcbody bd)) o
  := @JsPrettyRules.red_spec_call_default_2_body.

Definition historical_red_spec_call_default_2_empty_body :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bdo : option JsSyntax.funcbody) (o : JsSyntax.out),
       match bdo return Prop with
       | Some bd => JsSyntaxAux.funcbody_empty bd
       | None => True
       end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_default_3
            (JsSyntax.out_ter S
               (JsSyntax.res_normal
                  (JsSyntax.resvalue_value
                     (JsSyntax.value_prim JsSyntax.prim_undef))))) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_default_2 bdo) o
  := @JsPrettyRules.red_spec_call_default_2_empty_body.

Definition historical_red_spec_call_default_3_return :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_default_3
            (JsSyntax.out_ter S (JsSyntax.res_return rv)))
         (JsSyntax.out_ter S (JsSyntax.res_normal rv))
  := @JsPrettyRules.red_spec_call_default_3_return.

Definition historical_red_spec_call_default_3_normal :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_default_3
            (JsSyntax.out_ter S (JsSyntax.res_normal rv)))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_call_default_3_normal.

Definition historical_red_spec_construct_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_default l args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1 JsSyntax.construct_default l args)
         o
  := @JsPrettyRules.red_spec_construct_1_default.

Definition historical_red_spec_construct_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false false false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false true true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false true false
                                          false true true false)
                                       String.EmptyString)))))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_default_1 l args o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_default l args) o
  := @JsPrettyRules.red_spec_construct_default.

Definition historical_red_spec_construct_default_1 :
       forall (S0 S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l' : JsSyntax.object_loc) (vproto : JsSyntax.value)
         (O : JsSyntax.object) (l : JsSyntax.object_loc)
         (args : list JsSyntax.value) (v : JsSyntax.value)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.value vproto
         match
           LibLogic.classicT
             (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object)
           return JsSyntax.value
         with
         | left _ => v
         | right _ =>
             JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_object_proto)
         end ->
       @eq JsSyntax.object O
         (JsCommon.object_new vproto
            (String.String
               (Ascii.Ascii true true true true false false true false)
               (String.String
                  (Ascii.Ascii false true false false false true true false)
                  (String.String
                     (Ascii.Ascii false true false true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true false false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false) String.EmptyString))))))) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l' S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call l (JsSyntax.value_object l') args) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_construct_default_2 l' o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_construct_default_1 l args
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_construct_default_1.

Definition historical_red_spec_function_construct_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l' : JsSyntax.object_loc) (v v' : JsSyntax.value),
       @eq JsSyntax.value v'
         match
           LibLogic.classicT
             (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object)
           return JsSyntax.value
         with
         | left _ => v
         | right _ => JsSyntax.value_object l'
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_construct_default_2 l'
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (JsSyntax.out_ter S (JsSyntax.res_val v'))
  := @JsPrettyRules.red_spec_function_construct_2.

Definition historical_red_spec_create_new_function_in :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list String.string) (bd : JsSyntax.funcbody)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_creating_function_object args bd
            (JsSyntax.execution_ctx_lexical_env C)
            (JsSyntax.execution_ctx_strict C)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_create_new_function_in C args bd) o
  := @JsPrettyRules.red_spec_create_new_function_in.

Definition historical_red_spec_from_descriptor_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_from_descriptor_undef.

Definition historical_red_spec_from_descriptor_some :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_1 A o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_from_descriptor_some.

Definition historical_red_spec_from_descriptor_1_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Ad : JsSyntax.attributes_data) (A' : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.attributes_data_value Ad))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii false true true false true true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false) String.EmptyString)))))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_2 l Ad o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_1
            (JsSyntax.attributes_data_of Ad)
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_1_data.

Definition historical_red_spec_from_descriptor_2_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Ad : JsSyntax.attributes_data) (A' : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (b : bool) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.value_prim
                  (JsSyntax.prim_bool (JsSyntax.attributes_data_writable Ad))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true true false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii false true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false false true true false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true false true false false
                                       true true false) String.EmptyString))))))))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_4 l
            (JsSyntax.attributes_data_of Ad) o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_2 l Ad
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_2_data.

Definition historical_red_spec_from_descriptor_1_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Aa : JsSyntax.attributes_accessor) (A' : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.attributes_accessor_get Aa))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true true false false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_3 l Aa o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_1
            (JsSyntax.attributes_accessor_of Aa)
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_1_accessor.

Definition historical_red_spec_from_descriptor_3_accessor :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Aa : JsSyntax.attributes_accessor) (A' : JsSyntax.attributes)
         (l : JsSyntax.object_loc) (b : bool) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.attributes_accessor_set Aa))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false true true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_4 l
            (JsSyntax.attributes_accessor_of Aa) o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_3 l Aa
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_3_accessor.

Definition historical_red_spec_from_descriptor_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A A' : JsSyntax.attributes) (l : JsSyntax.object_loc)
         (b : bool) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.value_prim
                  (JsSyntax.prim_bool (JsCommon.attributes_enumerable A))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true false true false true true true false)
                     (String.String
                        (Ascii.Ascii true false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false false false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii false true false false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii false false true true
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii true false true false
                                             false true true false)
                                          String.EmptyString))))))))))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_5 l A o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_4 l A
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_4.

Definition historical_red_spec_from_descriptor_5 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A A' : JsSyntax.attributes) (l : JsSyntax.object_loc)
         (b : bool) (o o1 : JsSyntax.out),
       @eq JsSyntax.attributes A'
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_all_true
               (JsSyntax.value_prim
                  (JsSyntax.prim_bool (JsCommon.attributes_configurable A))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii false true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false false false
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false true false false
                                             false true true false)
                                          (String.String
                                             (Ascii.Ascii false false true
                                                true false true true false)
                                             (String.String
                                                (Ascii.Ascii true false true
                                                  false false true true false)
                                                String.EmptyString))))))))))))
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_from_descriptor_6 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_5 l A
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_from_descriptor_5.

Definition historical_red_spec_from_descriptor_6 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_from_descriptor_6 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_from_descriptor_6.

Definition historical_red_spec_call_throw_type_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_throw_type_error vthis args) o
  := @JsPrettyRules.red_spec_call_throw_type_error.

Definition historical_red_spec_call_global_eval :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bdirect : bool) (args : list JsSyntax.value)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval_1 bdirect v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval bdirect args) o
  := @JsPrettyRules.red_spec_call_global_eval.

Definition historical_red_spec_call_global_eval_1_not_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bdirect : bool) (v : JsSyntax.value),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_string) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval_1 bdirect v)
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_call_global_eval_1_not_string.

Definition historical_red_spec_call_global_eval_1_string_not_parse :
       forall (s : String.string) (b : bool) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (bdirect : bool)
         (o : JsSyntax.out),
       (forall p : JsSyntax.prog, not (JsCommon.parse s b p)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_syntax) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval_1 bdirect
            (JsSyntax.value_prim (JsSyntax.prim_string s))) o
  := @JsPrettyRules.red_spec_call_global_eval_1_string_not_parse.

Definition historical_red_spec_call_global_eval_1_string_parse :
       forall (s : String.string) (b : bool) (p : JsSyntax.prog)
         (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (bdirect : bool) (o : JsSyntax.out),
       JsCommon.parse s b p ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_entering_eval_code bdirect
            (JsSyntax.funcbody_intro p s)
            (JsPrettyInterm.spec_call_global_eval_2 p)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_eval_1 bdirect
            (JsSyntax.value_prim (JsSyntax.prim_string s))) o
  := @JsPrettyRules.red_spec_call_global_eval_1_string_parse.

Definition historical_red_spec_call_global_eval_2 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (p : JsSyntax.prog)
         (o : JsSyntax.out),
       JsPrettyRules.red_prog S C (JsPrettyInterm.prog_basic p) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_global_eval_3 o1)
         o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_global_eval_2 p)
         o
  := @JsPrettyRules.red_spec_call_global_eval_2.

Definition historical_red_spec_call_global_eval_3_normal_value :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_global_eval_3
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_call_global_eval_3_normal_value.

Definition historical_red_spec_call_global_eval_3_normal_empty :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_normal ->
       @eq JsSyntax.resvalue (JsSyntax.res_value R) JsSyntax.resvalue_empty ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_global_eval_3 (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_call_global_eval_3_normal_empty.

Definition historical_red_spec_call_global_eval_3_throw :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res),
       @eq JsSyntax.restype (JsSyntax.res_type R) JsSyntax.restype_throw ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_global_eval_3 (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S (JsSyntax.res_throw (JsSyntax.res_value R)))
  := @JsPrettyRules.red_spec_call_global_eval_3_throw.

Definition historical_red_spec_call_global_is_nan :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o o1 : JsSyntax.out)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_is_nan_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_global_is_nan
            vthis args) o
  := @JsPrettyRules.red_spec_call_global_is_nan.

Definition historical_red_spec_call_global_is_nan_1 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (n : JsNumber.number),
       @eq bool b
         match
           LibLogic.classicT (@eq JsNumber.number n JsNumber.nan) return bool
         with
         | left _ => true
         | right _ => false
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_global_is_nan_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_call_global_is_nan_1.

Definition historical_red_spec_call_global_is_finite :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o o1 : JsSyntax.out)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_global_is_finite_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_global_is_finite vthis args) o
  := @JsPrettyRules.red_spec_call_global_is_finite.

Definition historical_red_spec_call_global_is_finite_1 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (b : bool) (n : JsNumber.number),
       @eq bool b
         match
           LibLogic.classicT
             (or (@eq JsNumber.number n JsNumber.nan)
                (or (@eq JsNumber.number n JsNumber.infinity)
                   (@eq JsNumber.number n JsNumber.neg_infinity)))
           return bool
         with
         | left _ => false
         | right _ => true
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_global_is_finite_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_call_global_is_finite_1.

Definition historical_red_spec_call_object_call :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_call_1 v args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_object vthis
            args) o
  := @JsPrettyRules.red_spec_call_object_call.

Definition historical_red_spec_call_object_call_1_null_or_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (args : list JsSyntax.value),
       or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null))
         (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_call_1 v args) o
  := @JsPrettyRules.red_spec_call_object_call_1_null_or_undef.

Definition historical_red_spec_call_object_call_1_other :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (args : list JsSyntax.value),
       and
         (not (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null)))
         (not
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_call_1 v args) o
  := @JsPrettyRules.red_spec_call_object_call_1_other.

Definition historical_red_spec_call_object_new :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_new_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            args) o
  := @JsPrettyRules.red_spec_call_object_new.

Definition historical_red_spec_call_object_new_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_new_1 v)
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_call_object_new_1_object.

Definition historical_red_spec_call_object_new_1_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (ty : JsSyntax.type)
         (o : JsSyntax.out),
       @eq JsSyntax.type ty (JsCommon.type_of v) ->
       or (@eq JsSyntax.type ty JsSyntax.type_string)
         (or (@eq JsSyntax.type ty JsSyntax.type_bool)
            (@eq JsSyntax.type ty JsSyntax.type_number)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_new_1 v) o
  := @JsPrettyRules.red_spec_call_object_new_1_prim.

Definition historical_red_spec_call_object_new_1_null_or_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (O : JsSyntax.object)
         (l : JsSyntax.object_loc) (S' : JsSyntax.state),
       or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null))
         (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       @eq JsSyntax.object O
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_object_proto))
            (String.String
               (Ascii.Ascii true true true true false false true false)
               (String.String
                  (Ascii.Ascii false true false false false true true false)
                  (String.String
                     (Ascii.Ascii false true false true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true false false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false) String.EmptyString))))))) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_new_1 v)
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_new_1_null_or_undef.

Definition historical_red_spec_call_object_get_proto_of :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_proto_of_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_get_proto_of vthis args) o
  := @JsPrettyRules.red_spec_call_object_get_proto_of.

Definition historical_red_spec_call_object_get_proto_of_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (w : JsSyntax.prim) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_proto_of_1
            (JsSyntax.value_prim w)) o
  := @JsPrettyRules.red_spec_call_object_get_proto_of_1_not_object.

Definition historical_red_spec_call_object_get_proto_of_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value),
       JsCommon.object_proto S l v ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_proto_of_1
            (JsSyntax.value_object l))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_call_object_get_proto_of_1_object.

Definition historical_red_spec_call_object_get_own_prop_descriptor :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vx : JsSyntax.value) (o : JsSyntax.out)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value vo
            (@cons JsSyntax.value vx (@nil JsSyntax.value))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_own_prop_descriptor_1 vo vx) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_get_own_prop_descriptor vthis args) o
  := @JsPrettyRules.red_spec_call_object_get_own_prop_descriptor.

Definition historical_red_spec_call_object_get_own_prop_descriptor_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vx : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of vo) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_own_prop_descriptor_1 vo vx) o
  := @JsPrettyRules.red_spec_call_object_get_own_prop_descriptor_1_not_object.

Definition historical_red_spec_call_object_get_own_prop_descriptor_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vx : JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string vx) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_own_prop_descriptor_2 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_get_own_prop_descriptor_1
            (JsSyntax.value_object l) vx) o
  := @JsPrettyRules.red_spec_call_object_get_own_prop_descriptor_1_object.

Definition historical_red_spec_call_object_get_own_prop_descriptor_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_from_descriptor y) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_get_own_prop_descriptor_2 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x))))) o
  := @JsPrettyRules.red_spec_call_object_get_own_prop_descriptor_2.

Definition historical_red_spec_call_object_object_create :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vp vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value vo
            (@cons JsSyntax.value vp (@nil JsSyntax.value))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_1 vo vp) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_object_create
            vthis args) o
  := @JsPrettyRules.red_spec_call_object_object_create.

Definition historical_red_spec_call_object_object_create_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vp : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of vo) JsSyntax.type_object) ->
       not (@eq JsSyntax.type (JsCommon.type_of vo) JsSyntax.type_null) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_1 vo vp) o
  := @JsPrettyRules.red_spec_call_object_object_create_1_not_object.

Definition historical_red_spec_call_object_object_create_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vp : JsSyntax.value) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_object
            (@nil JsSyntax.value)) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_2 o1 vo vp) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_1 vo vp) o
  := @JsPrettyRules.red_spec_call_object_object_create_1_object.

Definition historical_red_spec_call_object_object_create_2 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (O O' : JsSyntax.object)
         (S' : JsSyntax.state) (vo vp : JsSyntax.value)
         (o : JsSyntax.out),
       JsCommon.object_binds S l O ->
       @eq JsSyntax.object O' (JsSyntaxAux.object_set_proto O vo) ->
       @eq JsSyntax.state S' (JsCommon.object_write S l O') ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_object_create_3 l vp) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_create_2
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
            vo vp) o
  := @JsPrettyRules.red_spec_call_object_object_create_2.

Definition historical_red_spec_call_object_object_create_3_def :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vp : JsSyntax.value)
         (o : JsSyntax.out),
       not (@eq JsSyntax.value vp (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_1
            (JsSyntax.value_object l) vp) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_3 l vp) o
  := @JsPrettyRules.red_spec_call_object_object_create_3_def.

Definition historical_red_spec_call_object_object_create_3_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_create_3 l
            (JsSyntax.value_prim JsSyntax.prim_undef))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_object_create_3_undef.

Definition historical_red_spec_call_object_object_define_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vx va : JsSyntax.value) (o : JsSyntax.out)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value vo
            (@cons JsSyntax.value vx
               (@cons JsSyntax.value va (@nil JsSyntax.value)))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_1 vo vx va) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_define_prop vthis args) o
  := @JsPrettyRules.red_spec_call_object_object_define_prop.

Definition historical_red_spec_call_object_object_define_prop_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vx va : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of vo) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_1 vo vx va) o
  := @JsPrettyRules.red_spec_call_object_object_define_prop_1_not_object.

Definition historical_red_spec_call_object_object_define_prop_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vx va : JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string vx) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_2 l o1 va) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_1
            (JsSyntax.value_object l) vx va) o
  := @JsPrettyRules.red_spec_call_object_object_define_prop_1_object.

Definition historical_red_spec_call_object_object_define_prop_2 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (va : JsSyntax.value) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor va) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_3 l x y) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_prop_2 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x)))) va) o
  := @JsPrettyRules.red_spec_call_object_object_define_prop_2.

Definition historical_red_spec_call_object_object_define_prop_3 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (s : String.string)
         (Desc : JsSyntax.descriptor) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l s Desc
            JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_prop_4 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_prop_3 l s
            (@JsSyntax.ret JsSyntax.descriptor S Desc)) o
  := @JsPrettyRules.red_spec_call_object_object_define_prop_3.

Definition historical_red_spec_call_object_object_define_prop_4 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_prop_4 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_object_define_prop_4.

Definition historical_red_spec_call_object_object_define_props :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vp : JsSyntax.value) (o : JsSyntax.out)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value vo
            (@cons JsSyntax.value vp (@nil JsSyntax.value))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_1 vo vp) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_define_props vthis args) o
  := @JsPrettyRules.red_spec_call_object_object_define_props.

Definition historical_red_spec_call_object_object_define_props_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vo vp : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of vo) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_1 vo vp) o
  := @JsPrettyRules.red_spec_call_object_object_define_props_1_not_object.

Definition historical_red_spec_call_object_object_define_props_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vp : JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vp) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_2 o1 l) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_1
            (JsSyntax.value_object l) vp) o
  := @JsPrettyRules.red_spec_call_object_object_define_props_1_object.

Definition historical_red_spec_call_object_object_define_props_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lp : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsCommon.object_properties_enumerable_keys_as_list S lp xs ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_3 l lp xs
            (@nil (prod JsSyntax.prop_name JsSyntax.attributes))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_props_2
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object lp)))
            l) o
  := @JsPrettyRules.red_spec_call_object_object_define_props_2.

Definition historical_red_spec_call_object_define_props_3_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lp : JsSyntax.object_loc)
         (Descs : list (prod JsSyntax.prop_name JsSyntax.attributes))
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_6 l Descs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_3 l lp
            (@nil JsSyntax.prop_name) Descs) o
  := @JsPrettyRules.red_spec_call_object_define_props_3_nil.

Definition historical_red_spec_call_object_define_props_3_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lp : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (xs : list JsSyntax.prop_name)
         (Descs : list (prod JsSyntax.prop_name JsSyntax.attributes))
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get lp x) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_4 o1 l lp x xs Descs)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_3 l lp
            (@cons JsSyntax.prop_name x xs) Descs) o
  := @JsPrettyRules.red_spec_call_object_define_props_3_cons.

Definition historical_red_spec_call_object_define_props_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (l lp : JsSyntax.object_loc)
         (o o1 : JsSyntax.out) (x : JsSyntax.prop_name)
         (xs : list JsSyntax.prop_name)
         (Descs : list (prod JsSyntax.prop_name JsSyntax.attributes))
         (y : JsSyntax.specret JsSyntax.attributes),
       @JsPrettyRules.red_spec JsSyntax.attributes S C
         (JsPrettyInterm.spec_to_descriptor v) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_5 l lp x xs Descs y)
         o1 ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_props_4
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l lp x xs Descs) o
  := @JsPrettyRules.red_spec_call_object_define_props_4.

Definition historical_red_spec_call_object_define_props_5 :
       forall (S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (l lp : JsSyntax.object_loc)
         (o : JsSyntax.out) (x : JsSyntax.prop_name)
         (xs : list JsSyntax.prop_name)
         (xAs : list (prod JsSyntax.prop_name JsSyntax.attributes)),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_3 l lp xs
            (@LibList.append (prod JsSyntax.prop_name JsSyntax.attributes)
               xAs
               (@cons (prod JsSyntax.prop_name JsSyntax.attributes)
                  (@pair JsSyntax.prop_name JsSyntax.attributes x A)
                  (@nil (prod JsSyntax.prop_name JsSyntax.attributes))))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_props_5 l lp x xs xAs
            (@JsSyntax.ret JsSyntax.attributes S A)) o
  := @JsPrettyRules.red_spec_call_object_define_props_5.

Definition historical_red_spec_call_object_define_props_6_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes)
         (xAs : list (prod JsSyntax.prop_name JsSyntax.attributes))
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x
            (JsCommon.descriptor_of_attributes A) JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_7 o1 l xAs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_6 l
            (@cons (prod JsSyntax.prop_name JsSyntax.attributes)
               (@pair JsSyntax.prop_name JsSyntax.attributes x A) xAs)) o
  := @JsPrettyRules.red_spec_call_object_define_props_6_cons.

Definition historical_red_spec_call_object_define_props_7 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc)
         (xAs : list (prod JsSyntax.prop_name JsSyntax.attributes))
         (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_6 l xAs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_define_props_7
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
            l xAs) o
  := @JsPrettyRules.red_spec_call_object_define_props_7.

Definition historical_red_spec_call_object_define_props_6_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_define_props_6 l
            (@nil (prod JsSyntax.prop_name JsSyntax.attributes)))
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_define_props_6_nil.

Definition historical_red_spec_call_object_seal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_seal_1 v)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_object_seal
            vthis args) o
  := @JsPrettyRules.red_spec_call_object_seal.

Definition historical_red_spec_call_object_seal_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_object_seal_1 v)
         o
  := @JsPrettyRules.red_spec_call_object_seal_1_not_object.

Definition historical_red_spec_call_object_seal_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsCommon.object_properties_keys_as_list S l xs ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_2 l xs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_1 (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_call_object_seal_1_object.

Definition historical_red_spec_call_object_seal_2_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (x : JsSyntax.prop_name) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_3 l x xs y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_2 l
            (@cons JsSyntax.prop_name x xs)) o
  := @JsPrettyRules.red_spec_call_object_seal_2_cons.

Definition historical_red_spec_call_object_seal_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (x : JsSyntax.prop_name) (A A' : JsSyntax.attributes)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.attributes A'
         match
           LibLogic.classicT
             (LibReflect.istrue (JsCommon.attributes_configurable A))
           return JsSyntax.attributes
         with
         | left _ => JsCommon.attributes_with_configurable A false
         | right _ => A
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_4 l xs o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_seal_3 l x xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_call_object_seal_3.

Definition historical_red_spec_call_object_seal_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_2 l xs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_seal_4 l xs
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_call_object_seal_4.

Definition historical_red_spec_call_object_seal_2_nil :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsCommon.object_heap_set_extensible false S l S' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_seal_2 l (@nil JsSyntax.prop_name))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_seal_2_nil.

Definition historical_red_spec_call_object_freeze :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_object_freeze
            vthis args) o
  := @JsPrettyRules.red_spec_call_object_freeze.

Definition historical_red_spec_call_object_freeze_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_1 v) o
  := @JsPrettyRules.red_spec_call_object_freeze_1_not_object.

Definition historical_red_spec_call_object_freeze_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsCommon.object_properties_keys_as_list S l xs ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_2 l xs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_1 (JsSyntax.value_object l))
         o
  := @JsPrettyRules.red_spec_call_object_freeze_1_object.

Definition historical_red_spec_call_object_freeze_2_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (x : JsSyntax.prop_name) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_3 l x xs y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_2 l
            (@cons JsSyntax.prop_name x xs)) o
  := @JsPrettyRules.red_spec_call_object_freeze_2_cons.

Definition historical_red_spec_call_object_freeze_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A A' : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out),
       @eq JsSyntax.attributes A'
         match A return JsSyntax.attributes with
         | JsSyntax.attributes_data_of Ad =>
             JsSyntax.attributes_data_of
               match
                 LibLogic.classicT
                   (LibReflect.istrue (JsSyntax.attributes_data_writable Ad))
                 return JsSyntax.attributes_data
               with
               | left _ => JsSyntaxAux.attributes_data_with_writable Ad false
               | right _ => Ad
               end
         | JsSyntax.attributes_accessor_of Aa =>
             JsSyntax.attributes_accessor_of Aa
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_4 l x xs
            (JsSyntax.full_descriptor_some A')) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_freeze_3 l x xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_call_object_freeze_3.

Definition historical_red_spec_call_object_freeze_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A A' : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o1 o : JsSyntax.out),
       @eq JsSyntax.attributes A'
         match
           LibLogic.classicT
             (LibReflect.istrue (JsCommon.attributes_configurable A))
           return JsSyntax.attributes
         with
         | left _ => JsCommon.attributes_with_configurable A false
         | right _ => A
         end ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l x
            (JsCommon.descriptor_of_attributes A') JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_5 l xs o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_4 l x xs
            (JsSyntax.full_descriptor_some A)) o
  := @JsPrettyRules.red_spec_call_object_freeze_4.

Definition historical_red_spec_call_object_freeze_5 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (xs : list JsSyntax.prop_name) (l : JsSyntax.object_loc)
         (b : bool) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_2 l xs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_freeze_5 l xs
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_call_object_freeze_5.

Definition historical_red_spec_call_object_freeze_2_nil :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsCommon.object_heap_set_extensible false S l S' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_freeze_2 l
            (@nil JsSyntax.prop_name))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_freeze_2_nil.

Definition historical_red_spec_call_object_prevent_extensions :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_prevent_extensions_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_prevent_extensions vthis args) o
  := @JsPrettyRules.red_spec_call_object_prevent_extensions.

Definition historical_red_spec_call_object_prevent_extensions_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_prevent_extensions_1 v) o
  := @JsPrettyRules.red_spec_call_object_prevent_extensions_not_object.

Definition historical_red_spec_call_object_prevent_extensions_object :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (O O' : JsSyntax.object) (l : JsSyntax.object_loc),
       JsCommon.object_binds S l O ->
       @eq JsSyntax.object O' (JsSyntaxAux.object_with_extension O false) ->
       @eq JsSyntax.state S' (JsCommon.object_write S l O') ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_prevent_extensions_1
            (JsSyntax.value_object l))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_object_prevent_extensions_object.

Definition historical_red_spec_call_object_is_sealed :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_is_sealed vthis args) o
  := @JsPrettyRules.red_spec_call_object_is_sealed.

Definition historical_red_spec_call_object_is_sealed_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_1 v) o
  := @JsPrettyRules.red_spec_call_object_is_sealed_1_not_object.

Definition historical_red_spec_call_object_is_sealed_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsCommon.object_properties_keys_as_list S l xs ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_2 l xs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_call_object_is_sealed_1_object.

Definition historical_red_spec_call_object_is_sealed_2_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (x : JsSyntax.prop_name) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_3 l xs y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_2 l
            (@cons JsSyntax.prop_name x xs)) o
  := @JsPrettyRules.red_spec_call_object_is_sealed_2_cons.

Definition historical_red_spec_call_object_is_sealed_3_prop_configurable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc),
       @eq bool (JsCommon.attributes_configurable A) true ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_is_sealed_3 l xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A)))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_is_sealed_3_prop_configurable.

Definition historical_red_spec_call_object_is_sealed_3_prop_not_configurable :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_2 l xs) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_is_sealed_3 l xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_call_object_is_sealed_3_prop_not_configurable.

Definition historical_red_spec_call_object_is_sealed_2_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsCommon.object_extensible S l b ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_sealed_2 l
            (@nil JsSyntax.prop_name))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool (negb b)))))
  := @JsPrettyRules.red_spec_call_object_is_sealed_2_nil.

Definition historical_red_spec_call_object_is_frozen :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_is_frozen vthis args) o
  := @JsPrettyRules.red_spec_call_object_is_frozen.

Definition historical_red_spec_call_object_is_frozen_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_1 v) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_1_not_object.

Definition historical_red_spec_call_object_is_frozen_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (o : JsSyntax.out),
       JsCommon.object_properties_keys_as_list S l xs ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_2 l xs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_1_object.

Definition historical_red_spec_call_object_is_frozen_2_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (xs : list JsSyntax.prop_name)
         (x : JsSyntax.prop_name) (o : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_3 l xs y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_2 l
            (@cons JsSyntax.prop_name x xs)) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_2_cons.

Definition historical_red_spec_call_object_is_frozen_3_desc_is_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       JsCommon.attributes_is_data A ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_4 l xs
            (JsSyntax.full_descriptor_some A)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_is_frozen_3 l xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_3_desc_is_data.

Definition historical_red_spec_call_object_is_frozen_3_desc_is_not_data :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       not (JsCommon.attributes_is_data A) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_5 l xs
            (JsSyntax.full_descriptor_some A)) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_is_frozen_3 l xs
            (JsPrettyInterm.dret S (JsSyntax.full_descriptor_some A))) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_3_desc_is_not_data.

Definition historical_red_spec_call_object_is_frozen_4_prop_is_writable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc),
       @eq bool (JsCommon.attributes_writable A) true ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_4 l xs
            (JsSyntax.full_descriptor_some A))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_is_frozen_4_prop_is_writable.

Definition historical_red_spec_call_object_is_frozen_4_prop_is_not_writable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_writable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_5 l xs
            (JsSyntax.full_descriptor_some A)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_4 l xs
            (JsSyntax.full_descriptor_some A)) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_4_prop_is_not_writable.

Definition historical_red_spec_call_object_is_frozen_5_prop_configurable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc),
       @eq bool (JsCommon.attributes_configurable A) true ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_5 l xs
            (JsSyntax.full_descriptor_some A))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_is_frozen_5_prop_configurable.

Definition historical_red_spec_call_object_is_frozen_5_prop_not_configurable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (xs : list JsSyntax.prop_name)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq bool (JsCommon.attributes_configurable A) false ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_2 l xs) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_5 l xs
            (JsSyntax.full_descriptor_some A)) o
  := @JsPrettyRules.red_spec_call_object_is_frozen_5_prop_not_configurable.

Definition historical_red_spec_call_object_is_frozen_2_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsCommon.object_extensible S l b ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_frozen_2 l
            (@nil JsSyntax.prop_name))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool (negb b)))))
  := @JsPrettyRules.red_spec_call_object_is_frozen_2_nil.

Definition historical_red_spec_call_object_is_extensible :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_extensible_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_is_extensible vthis args) o
  := @JsPrettyRules.red_spec_call_object_is_extensible.

Definition historical_red_spec_call_object_is_extensible_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_extensible_1 v) o
  := @JsPrettyRules.red_spec_call_object_is_extensible_1_not_object.

Definition historical_red_spec_call_object_is_extensible_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsCommon.object_extensible S l b ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_is_extensible_1
            (JsSyntax.value_object l))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_call_object_is_extensible_1_object.

Definition historical_red_spec_call_object_proto_to_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_to_string_1 vthis) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_object_proto_to_string.

Definition historical_red_spec_call_object_proto_to_string_1_undef :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_to_string_1
            (JsSyntax.value_prim JsSyntax.prim_undef))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim
                  (JsSyntax.prim_string
                     (String.String
                        (Ascii.Ascii true true false true true false true
                           false)
                        (String.String
                           (Ascii.Ascii true true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true false true false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true false true false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false false true false
                                             true true true false)
                                          (String.String
                                             (Ascii.Ascii false false false
                                                false false true false false)
                                             (String.String
                                                (Ascii.Ascii true false true
                                                  false true false true false)
                                                (String.String
                                                  (Ascii.Ascii false true
                                                  true true false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false false
                                                  true false false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii true false
                                                  true false false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false true
                                                  true false false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii true false
                                                  false true false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false true
                                                  true true false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii true false
                                                  true false false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false false
                                                  true false false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii true false
                                                  true true true false true
                                                  false) String.EmptyString))))))))))))))))))))))
  := @JsPrettyRules.red_spec_call_object_proto_to_string_1_undef.

Definition historical_red_spec_call_object_proto_to_string_1_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_to_string_1
            (JsSyntax.value_prim JsSyntax.prim_null))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim
                  (JsSyntax.prim_string
                     (String.String
                        (Ascii.Ascii true true false true true false true
                           false)
                        (String.String
                           (Ascii.Ascii true true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true false true false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true false true false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false false true false
                                             true true true false)
                                          (String.String
                                             (Ascii.Ascii false false false
                                                false false true false false)
                                             (String.String
                                                (Ascii.Ascii false true true
                                                  true false false true false)
                                                (String.String
                                                  (Ascii.Ascii true false
                                                  true false true true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false false
                                                  true true false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii false false
                                                  true true false true true
                                                  false)
                                                  (String.String
                                                  (Ascii.Ascii true false
                                                  true true true false true
                                                  false) String.EmptyString)))))))))))))))))
  := @JsPrettyRules.red_spec_call_object_proto_to_string_1_null.

Definition historical_red_spec_call_object_proto_to_string_1_other :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o o1 : JsSyntax.out),
       not
         (or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null))
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_to_string_2 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_to_string_1 v) o
  := @JsPrettyRules.red_spec_call_object_proto_to_string_1_other.

Definition historical_red_spec_call_object_proto_to_string_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (s sclass : String.string),
       JsCommon.object_class S l sclass ->
       @eq String.string s
         (String.append
            (String.String
               (Ascii.Ascii true true false true true false true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false true false false false true true
                        false)
                     (String.String
                        (Ascii.Ascii false true false true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false false true false true
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii false false false false
                                       false true false false)
                                    String.EmptyString))))))))
            (String.append sclass
               (String.String
                  (Ascii.Ascii true false true true true false true false)
                  String.EmptyString))) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_proto_to_string_2
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_spec_call_object_proto_to_string_2.

Definition historical_red_spec_call_object_proto_value_of :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_value_of vthis args) o
  := @JsPrettyRules.red_spec_call_object_proto_value_of.

Definition historical_red_spec_call_object_proto_has_own_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_1 o1 vthis) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_has_own_prop vthis args) o
  := @JsPrettyRules.red_spec_call_object_proto_has_own_prop.

Definition historical_red_spec_call_object_proto_has_own_prop_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (s : String.string)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_2 o1 s) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_1
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))) vthis) o
  := @JsPrettyRules.red_spec_call_object_proto_has_own_prop_1.

Definition historical_red_spec_call_object_proto_has_own_prop_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (s : String.string)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S' C
         (JsPrettyInterm.spec_object_get_own_prop l s) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_3 y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_2
            (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
            s) o
  := @JsPrettyRules.red_spec_call_object_proto_has_own_prop_2.

Definition historical_red_spec_call_object_proto_has_own_prop_3_undef :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_3
            (@JsSyntax.ret JsSyntax.full_descriptor S'
               JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_proto_has_own_prop_3_undef.

Definition historical_red_spec_call_object_proto_has_own_prop_3_not_undef :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_has_own_prop_3
            (JsPrettyInterm.dret S' (JsSyntax.full_descriptor_some A)))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_call_object_proto_has_own_prop_3_not_undef.

Definition historical_red_spec_call_object_proto_is_prototype_of_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_1 v vthis)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_is_prototype_of vthis args) o
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_not_object.

Definition historical_red_spec_call_object_proto_is_prototype_of_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v vthis : JsSyntax.value),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_1 v vthis)
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_1_not_object.

Definition historical_red_spec_call_object_proto_is_prototype_of_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vthis : JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_2 o1 l) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_1
            (JsSyntax.value_object l) vthis) o
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_1_object.

Definition historical_red_spec_call_object_proto_is_prototype_of_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lthis : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_3 lthis l)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_2
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_object lthis))) l) o
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_2.

Definition historical_red_spec_call_object_proto_is_prototype_of_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l lthis : JsSyntax.object_loc) (vproto : JsSyntax.value)
         (o : JsSyntax.out),
       JsCommon.object_proto S l vproto ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_4 lthis
            vproto) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_3 lthis l)
         o
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_3.

Definition historical_red_spec_call_object_proto_is_prototype_of_4_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lthis : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_4 lthis
            (JsSyntax.value_prim JsSyntax.prim_null))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_4_null.

Definition historical_red_spec_call_object_proto_is_prototype_of_4_equal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lthis : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_4 lthis
            (JsSyntax.value_object lthis))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_4_equal.

Definition historical_red_spec_call_object_proto_is_prototype_of_4_not_equal :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lthis lproto : JsSyntax.object_loc) (o : JsSyntax.out),
       not (@eq JsSyntax.object_loc lproto lthis) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_3 lthis
            lproto) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_is_prototype_of_2_4 lthis
            (JsSyntax.value_object lproto)) o
  := @JsPrettyRules.red_spec_call_object_proto_is_prototype_of_4_not_equal.

Definition historical_red_spec_call_object_proto_prop_is_enumerable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_1 v vthis)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_prop_is_enumerable vthis args) o
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable.

Definition historical_red_spec_call_object_proto_prop_is_enumerable_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v vthis : JsSyntax.value) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_2 vthis o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_1 v vthis)
         o
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable_1.

Definition historical_red_spec_call_object_proto_prop_is_enumerable_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (s : String.string)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_3 o1 s) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_2 vthis
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s))))) o
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable_2.

Definition historical_red_spec_call_object_proto_prop_is_enumerable_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (o : JsSyntax.out) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S' C
         (JsPrettyInterm.spec_object_get_own_prop l x) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_4 y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_3
            (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
            x) o
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable_3.

Definition historical_red_spec_call_object_proto_prop_is_enumerable_4_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_4
            (JsPrettyInterm.dret S0 JsSyntax.full_descriptor_undef))
         (JsSyntax.out_ter S0
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable_4_undef.

Definition historical_red_spec_call_object_proto_prop_is_enumerable_4_not_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes) (b : bool),
       @eq bool b (JsCommon.attributes_enumerable A) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_object_proto_prop_is_enumerable_4
            (JsPrettyInterm.dret S0 (JsSyntax.full_descriptor_some A)))
         (JsSyntax.out_ter S0
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_call_object_proto_prop_is_enumerable_4_not_undef.

Definition historical_red_spec_call_function_proto_invoked :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_function_proto
            vthis args)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_call_function_proto_invoked.

Definition historical_red_spec_object_get_1_function :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_default vthis
            l x) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_function_get_1 l x o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get_1 JsSyntax.builtin_get_function
            vthis l x) o
  := @JsPrettyRules.red_spec_object_get_1_function.

Definition historical_red_spec_function_get_1_error :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value) (o : JsSyntax.out),
       JsCommon.spec_function_get_error_case S x v ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_function_get_1 l x
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_function_get_1_error.

Definition historical_red_spec_function_get_1_normal :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (v : JsSyntax.value),
       not (JsCommon.spec_function_get_error_case S x v) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_function_get_1 l x
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_function_get_1_normal.

Definition historical_red_spec_call_function_not_callable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       not (JsCommon.is_callable S vthis) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_call vthis args) o
  := @JsPrettyRules.red_spec_call_function_not_callable.

Definition historical_red_spec_call_function_callable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out) (this : JsSyntax.object_loc)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (thisArg : JsSyntax.value) (arguments : list JsSyntax.value),
       @eq JsSyntax.value vthis (JsSyntax.value_object this) ->
       JsCommon.is_callable S (JsSyntax.value_object this) ->
       JsPrettyInterm.arguments_first_and_rest args
         (@pair JsSyntax.value (list JsSyntax.value) thisArg arguments) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call this thisArg arguments) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_call vthis args) o
  := @JsPrettyRules.red_spec_call_function_callable.

Definition historical_red_spec_object_has_instance_1_function_prim :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (w : JsSyntax.prim),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance_1
            JsSyntax.builtin_has_instance_function l
            (JsSyntax.value_prim w))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_object_has_instance_1_function_prim.

Definition historical_red_spec_object_has_instance_1_function_object :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l lv : JsSyntax.object_loc)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false false false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false true true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false true false
                                          false true true false)
                                       String.EmptyString)))))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_1 lv o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance_1
            JsSyntax.builtin_has_instance_function l
            (JsSyntax.value_object lv)) o
  := @JsPrettyRules.red_spec_object_has_instance_1_function_object.

Definition historical_red_spec_function_has_instance_1_prim :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lv : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_function_has_instance_1 lv
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_function_has_instance_1_prim.

Definition historical_red_spec_function_has_instance_1_object :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lv lo : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_2 lo lv) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_function_has_instance_1 lv
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object lo))))
         o
  := @JsPrettyRules.red_spec_function_has_instance_1_object.

Definition historical_red_spec_function_has_instance_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lo lv : JsSyntax.object_loc) (vproto : JsSyntax.value)
         (o : JsSyntax.out),
       JsCommon.object_proto S lv vproto ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_3 lo vproto) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_2 lo lv) o
  := @JsPrettyRules.red_spec_function_has_instance_2.

Definition historical_red_spec_function_has_instance_3_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lo : JsSyntax.object_loc),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_3 lo
            (JsSyntax.value_prim JsSyntax.prim_null))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_function_has_instance_3_null.

Definition historical_red_spec_function_has_instance_3_eq :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lo lv : JsSyntax.object_loc),
       @eq JsSyntax.object_loc lv lo ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_3 lo
            (JsSyntax.value_object lv))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_function_has_instance_3_eq.

Definition historical_red_spec_function_has_instance_3_neq :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (lo lv : JsSyntax.object_loc) (o : JsSyntax.out),
       not (@eq JsSyntax.object_loc lv lo) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_2 lo lv) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_3 lo
            (JsSyntax.value_object lv)) o
  := @JsPrettyRules.red_spec_function_has_instance_3_neq.

Definition historical_red_spec_function_proto_to_string_not_callable :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       not (JsCommon.is_callable S vthis) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_function_proto_to_string_not_callable.

Definition historical_red_spec_function_apply_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (o : JsSyntax.out)
         (args : list JsSyntax.value),
       not (JsCommon.is_callable S vthis) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_apply vthis args) o
  := @JsPrettyRules.red_spec_function_apply_1.

Definition historical_red_spec_function_apply_1_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (o : JsSyntax.out)
         (func : JsSyntax.object_loc) (args : list JsSyntax.value)
         (thisArg argArray : JsSyntax.value),
       JsCommon.is_callable S vthis ->
       @eq JsSyntax.value vthis (JsSyntax.value_object func) ->
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value thisArg
            (@cons JsSyntax.value argArray (@nil JsSyntax.value))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply func thisArg argArray) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_apply vthis args) o
  := @JsPrettyRules.red_spec_function_apply_1_2.

Definition historical_red_spec_function_apply_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg argArray : JsSyntax.value)
         (o : JsSyntax.out),
       or
         (@eq JsSyntax.value argArray
            (JsSyntax.value_prim JsSyntax.prim_null))
         (@eq JsSyntax.value argArray
            (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call func thisArg (@nil JsSyntax.value)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply func thisArg argArray) o
  := @JsPrettyRules.red_spec_function_apply_2.

Definition historical_red_spec_function_apply_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg argArray : JsSyntax.value)
         (array : JsSyntax.object_loc) (o : JsSyntax.out),
       and
         (not
            (@eq JsSyntax.value argArray
               (JsSyntax.value_prim JsSyntax.prim_null)))
         (and
            (not
               (@eq JsSyntax.value argArray
                  (JsSyntax.value_prim JsSyntax.prim_undef)))
            (not (@eq JsSyntax.value argArray (JsSyntax.value_object array)))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply func thisArg argArray) o
  := @JsPrettyRules.red_spec_function_apply_3.

Definition historical_red_spec_function_apply_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg argArray : JsSyntax.value)
         (array : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       @eq JsSyntax.value argArray (JsSyntax.value_object array) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get array
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply_1 func thisArg array o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply func thisArg argArray) o
  := @JsPrettyRules.red_spec_function_apply_4.

Definition historical_red_spec_function_apply_5 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg : JsSyntax.value)
         (array : JsSyntax.object_loc) (v : JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S' C
         (JsPrettyInterm.spec_to_uint32 v) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_apply_2 func thisArg array y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply_1 func thisArg array
            (JsSyntax.out_ter S' (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_function_apply_5.

Definition historical_red_spec_function_apply_6 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg : JsSyntax.value)
         (array : JsSyntax.object_loc) (ilen : BinNums.Z)
         (y : JsSyntax.specret (list JsSyntax.value))
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec (list JsSyntax.value) S' C
         (JsPrettyInterm.spec_function_proto_apply_get_args array BinNums.Z0
            ilen) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_apply_3 func thisArg y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply_2 func thisArg array
            (@JsSyntax.ret BinNums.Z S' ilen)) o
  := @JsPrettyRules.red_spec_function_apply_6.

Definition historical_red_spec_function_apply_7 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (func : JsSyntax.object_loc) (thisArg : JsSyntax.value)
         (argList : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call func thisArg argList) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_apply_3 func thisArg
            (@JsSyntax.ret (list JsSyntax.value) S' argList)) o
  := @JsPrettyRules.red_spec_function_apply_7.

Definition historical_red_spec_function_bind_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (o : JsSyntax.out)
         (args : list JsSyntax.value),
       not (JsCommon.is_callable S vthis) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_bind vthis args) o
  := @JsPrettyRules.red_spec_function_bind_1.

Definition historical_red_spec_function_bind_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (target : JsSyntax.object_loc)
         (thisArg : JsSyntax.value) (A : list JsSyntax.value)
         (o : JsSyntax.out) (args : list JsSyntax.value),
       JsCommon.is_callable S vthis ->
       @eq JsSyntax.value vthis (JsSyntax.value_object target) ->
       JsPrettyInterm.arguments_first_and_rest args
         (@pair JsSyntax.value (list JsSyntax.value) thisArg A) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_1 target thisArg A) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_function_proto_bind vthis args) o
  := @JsPrettyRules.red_spec_function_bind_2.

Definition historical_red_spec_function_bind_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l target : JsSyntax.object_loc) (thisArg : JsSyntax.value)
         (A : list JsSyntax.value) (O1 O2 O3 O4 O5 O6 O7 : JsSyntax.object)
         (o : JsSyntax.out),
       @eq JsSyntax.object O1
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_object_proto))
            (String.String
               (Ascii.Ascii true true true true false false true false)
               (String.String
                  (Ascii.Ascii false true false false false true true false)
                  (String.String
                     (Ascii.Ascii false true false true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true false false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false false true false true true
                                 true false) String.EmptyString))))))) ->
       @eq JsSyntax.object O2
         (JsSyntaxAux.object_with_get O1 JsSyntax.builtin_get_function) ->
       @eq JsSyntax.object O3
         (JsSyntaxAux.object_with_details O2 (@None JsSyntax.lexical_env)
            (@None (list String.string)) (@None JsSyntax.funcbody)
            (@Some JsSyntax.object_loc target) (@Some JsSyntax.value thisArg)
            (@Some (list JsSyntax.value) A) (@None JsSyntax.object_loc)) ->
       @eq JsSyntax.object O4
         (JsSyntaxAux.object_set_class O3
            (String.String
               (Ascii.Ascii false true true false false false true false)
               (String.String
                  (Ascii.Ascii true false true false true true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii true false false true false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true true true false
                                       true true false) String.EmptyString))))))))) ->
       @eq JsSyntax.object O5
         (JsSyntaxAux.object_set_proto O4
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_function_proto))) ->
       @eq JsSyntax.object O6
         (JsSyntaxAux.object_with_invokation O5
            (@Some JsSyntax.construct JsSyntax.construct_after_bind)
            (@Some JsSyntax.call JsSyntax.call_after_bind)
            (@Some JsSyntax.builtin_has_instance
               JsSyntax.builtin_has_instance_after_bind)) ->
       @eq JsSyntax.object O7 (JsSyntaxAux.object_set_extensible O6 true) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O7) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_bind_2 l
            (JsSyntax.value_object target) A) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_1 target thisArg A) o
  := @JsPrettyRules.red_spec_function_bind_3.

Definition historical_red_spec_function_bind_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l target : JsSyntax.object_loc) (A : list JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z) (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length target A) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_3 l y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_2 l
            (JsSyntax.value_object target) A) o
  := @JsPrettyRules.red_spec_function_bind_4.

Definition historical_red_spec_function_bind_5 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_bind_4 l length) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_3 l
            (@JsSyntax.ret BinNums.Z S' length)) o
  := @JsPrettyRules.red_spec_function_bind_5.

Definition historical_red_spec_function_bind_6 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (A : JsSyntax.attributes) (o : JsSyntax.out),
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number (JsNumber.of_int length))) false
               false false)) ->
       JsCommon.object_set_property S l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString)))))) A S' ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_bind_5 l) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_4 l length) o
  := @JsPrettyRules.red_spec_function_bind_6.

Definition historical_red_spec_function_bind_7 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out)
         (vthrower : JsSyntax.value) (A : JsSyntax.attributes),
       @eq JsSyntax.value vthrower
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_throw_type_error)) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro vthrower vthrower false false)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii false false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false) String.EmptyString))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_6 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_5 l) o
  := @JsPrettyRules.red_spec_function_bind_7.

Definition historical_red_spec_function_bind_8 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out)
         (vthrower : JsSyntax.value) (A : JsSyntax.attributes)
         (b : bool),
       @eq JsSyntax.value vthrower
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_throw_type_error)) ->
       @eq JsSyntax.attributes A
         (JsSyntax.attributes_accessor_of
            (JsSyntax.attributes_accessor_intro vthrower vthrower false false)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_define_own_prop l
            (String.String
               (Ascii.Ascii true false false false false true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false false true false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true true false false
                                          true true true false)
                                       String.EmptyString)))))))))
            (JsCommon.descriptor_of_attributes A) false) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_function_proto_bind_7 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_6 l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         o
  := @JsPrettyRules.red_spec_function_bind_8.

Definition historical_red_spec_function_bind_9 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (b : bool),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_proto_bind_7 l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_function_bind_9.

Definition historical_red_spec_call_1_after_bind_full :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (this : JsSyntax.value)
         (args : list JsSyntax.value) (o : JsSyntax.out)
         (boundArgs : list JsSyntax.value) (boundThis : JsSyntax.value)
         (target : JsSyntax.object_loc) (arguments : list JsSyntax.value),
       @JsCommon.object_method (option (list JsSyntax.value))
         JsSyntax.object_bound_args_ S l
         (@Some (list JsSyntax.value) boundArgs) ->
       @JsCommon.object_method (option JsSyntax.value)
         JsSyntax.object_bound_this_ S l (@Some JsSyntax.value boundThis) ->
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_target_function_ S l
         (@Some JsSyntax.object_loc target) ->
       @eq (list JsSyntax.value) arguments
         (@LibList.append JsSyntax.value boundArgs args) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call target boundThis arguments) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_1 JsSyntax.call_after_bind l this args) o
  := @JsPrettyRules.red_spec_call_1_after_bind_full.

Definition historical_red_spec_construct_1_after_bind :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o : JsSyntax.out) (target : JsSyntax.object_loc),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_target_function_ S l
         (@Some JsSyntax.object_loc target) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1_after_bind l args target) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1 JsSyntax.construct_after_bind l
            args) o
  := @JsPrettyRules.red_spec_construct_1_after_bind.

Definition historical_red_spec_construct_1_after_bind_1_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (co : JsSyntax.construct) (o : JsSyntax.out)
         (target : JsSyntax.object_loc)
         (boundArgs arguments : list JsSyntax.value),
       @JsCommon.object_method (option JsSyntax.construct)
         JsSyntax.object_construct_ S target (@Some JsSyntax.construct co) ->
       @JsCommon.object_method (option (list JsSyntax.value))
         JsSyntax.object_bound_args_ S l
         (@Some (list JsSyntax.value) boundArgs) ->
       @eq (list JsSyntax.value) arguments
         (@LibList.append JsSyntax.value boundArgs args) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1 co target arguments) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1_after_bind l args target) o
  := @JsPrettyRules.red_spec_construct_1_after_bind_1_some.

Definition historical_red_spec_construct_1_after_bind_1_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (target : JsSyntax.object_loc) (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.construct)
         JsSyntax.object_construct_ S target (@None JsSyntax.construct) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_1_after_bind l args target) o
  := @JsPrettyRules.red_spec_construct_1_after_bind_1_none.

Definition historical_red_spec_object_has_instance_after_bind :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_after_bind_1 l v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance_1
            JsSyntax.builtin_has_instance_after_bind l v) o
  := @JsPrettyRules.red_spec_object_has_instance_after_bind.

Definition historical_red_spec_function_has_instance_after_bind_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l l' : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_target_function_ S l (@Some JsSyntax.object_loc l') ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_after_bind_2 l' v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_after_bind_1 l v) o
  := @JsPrettyRules.red_spec_function_has_instance_after_bind_1.

Definition historical_red_spec_function_has_instance_after_bind_2_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l' : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.builtin_has_instance)
         JsSyntax.object_has_instance_ S l'
         (@None JsSyntax.builtin_has_instance) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_after_bind_2 l' v) o
  := @JsPrettyRules.red_spec_function_has_instance_after_bind_2_none.

Definition historical_red_spec_function_has_instance_after_bind_2_some :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (B : JsSyntax.builtin_has_instance) (l' : JsSyntax.object_loc)
         (v : JsSyntax.value) (o : JsSyntax.out),
       @JsCommon.object_method (option JsSyntax.builtin_has_instance)
         JsSyntax.object_has_instance_ S l'
         (@Some JsSyntax.builtin_has_instance B) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_instance_1 B l' v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_function_has_instance_after_bind_2 l' v) o
  := @JsPrettyRules.red_spec_function_has_instance_after_bind_2_some.

Definition historical_red_spec_call_to_construct_array :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_array args)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_array vthis
            args) o
  := @JsPrettyRules.red_spec_call_to_construct_array.

Definition historical_red_spec_call_array_new_no_args :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       @eq (list JsSyntax.value) args (@nil JsSyntax.value) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_array_new_1 args)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_array args)
         o
  := @JsPrettyRules.red_spec_call_array_new_no_args.

Definition historical_red_spec_call_array_new_multiple_args :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (v1 v2 : JsSyntax.value)
         (vs : list JsSyntax.value) (o : JsSyntax.out),
       @eq (list JsSyntax.value) args
         (@cons JsSyntax.value v1 (@cons JsSyntax.value v2 vs)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_array_new_1 args)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_array args)
         o
  := @JsPrettyRules.red_spec_call_array_new_multiple_args.

Definition historical_red_spec_call_array_new_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (O O' : JsSyntax.object)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq JsSyntax.object O'
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_array_proto))
            (String.String
               (Ascii.Ascii true false false false false false true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii false true false false true true true false)
                     (String.String
                        (Ascii.Ascii true false false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true true true true
                              false) String.EmptyString)))))) ->
       @eq JsSyntax.object O
         (JsSyntaxAux.object_for_array O'
            JsSyntax.builtin_define_own_prop_array) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_new_2 l args) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_call_array_new_1 args)
         o
  := @JsPrettyRules.red_spec_call_array_new_1.

Definition historical_red_spec_call_array_new_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsCommon.object_set_property S l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString))))))
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int
                        (LibInt.my_Z_of_nat
                           (@LibList.length JsSyntax.value args))))) true
               false false)) S' ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_new_3 l args BinNums.Z0) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_2 l args) o
  := @JsPrettyRules.red_spec_call_array_new_2.

Definition historical_red_spec_call_array_new_3_nonempty :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (vs : list JsSyntax.value) (ilen : BinNums.Z)
         (o : JsSyntax.out),
       JsCommon.object_set_property S l
         (JsNumber.to_string (JsNumber.of_int ilen))
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro v true true true)) S' ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_new_3 l vs
            (BinInt.Z.add ilen (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_3 l (@cons JsSyntax.value v vs)
            ilen) o
  := @JsPrettyRules.red_spec_call_array_new_3_nonempty.

Definition historical_red_spec_call_array_new_3_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (ilen : BinNums.Z),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_3 l (@nil JsSyntax.value) ilen)
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_array_new_3_empty.

Definition historical_red_spec_call_array_new_single_arg :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (v : JsSyntax.value)
         (o : JsSyntax.out),
       @eq (list JsSyntax.value) args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_1 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_array args)
         o
  := @JsPrettyRules.red_spec_call_array_new_single_arg.

Definition historical_red_spec_call_array_new_single_allocate :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (O O' : JsSyntax.object)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       @eq JsSyntax.object O'
         (JsCommon.object_new
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_array_proto))
            (String.String
               (Ascii.Ascii true false false false false false true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii false true false false true true true false)
                     (String.String
                        (Ascii.Ascii true false false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true true true true
                              false) String.EmptyString)))))) ->
       @eq JsSyntax.object O
         (JsSyntaxAux.object_for_array O'
            JsSyntax.builtin_define_own_prop_array) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_new_single_2 l v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_1 v) o
  := @JsPrettyRules.red_spec_call_array_new_single_allocate.

Definition historical_red_spec_call_array_new_single_not_prim_number :
       forall (S S' S'' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (n : JsNumber.number),
       not
         (@eq JsSyntax.value v (JsSyntax.value_prim (JsSyntax.prim_number n))) ->
       JsCommon.object_set_property S l
         (String.String
            (Ascii.Ascii false false false false true true false false)
            String.EmptyString)
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro v true true true)) S' ->
       JsCommon.object_set_property S' l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString))))))
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int (BinNums.Zpos BinNums.xH)))) true false
               false)) S'' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_2 l v)
         (JsSyntax.out_ter S'' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_array_new_single_not_prim_number.

Definition historical_red_spec_call_array_new_single_prim_number :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out) (n : JsNumber.number)
         (y : JsSyntax.specret BinNums.Z),
       @eq JsSyntax.value v (JsSyntax.value_prim (JsSyntax.prim_number n)) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32
            (JsSyntax.value_prim (JsSyntax.prim_number n))) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_3 l n y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_2 l v) o
  := @JsPrettyRules.red_spec_call_array_new_single_prim_number.

Definition historical_red_spec_call_array_new_single_number_correct :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (n : JsNumber.number)
         (ilen : BinNums.Z) (o : JsSyntax.out),
       @eq JsNumber.number (JsNumber.of_int ilen) n ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_new_single_4 l ilen) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_3 l n
            (@JsSyntax.ret BinNums.Z S' ilen)) o
  := @JsPrettyRules.red_spec_call_array_new_single_number_correct.

Definition historical_red_spec_call_array_new_single_set_length :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (ilen : BinNums.Z),
       JsCommon.object_set_property S l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString))))))
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro
               (JsSyntax.value_prim
                  (JsSyntax.prim_number (JsNumber.of_int ilen))) true false
               false)) S' ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_4 l ilen)
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_call_array_new_single_set_length.

Definition historical_red_spec_call_array_new_single_number_incorrect :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (n : JsNumber.number)
         (ilen : BinNums.Z) (o : JsSyntax.out),
       not (@eq JsNumber.number (JsNumber.of_int ilen) n) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_error JsSyntax.native_error_range) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_new_single_3 l n
            (@JsSyntax.ret BinNums.Z S' ilen)) o
  := @JsPrettyRules.red_spec_call_array_new_single_number_incorrect.

Definition historical_red_spec_call_array_is_array_fetch_arg :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (o : JsSyntax.out)
         (args : list JsSyntax.value) (arg : JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value arg (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_1 arg) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_array_is_array
            vthis args) o
  := @JsPrettyRules.red_spec_call_array_is_array_fetch_arg.

Definition historical_red_spec_call_array_is_array_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (arg : JsSyntax.value),
       not (@eq JsSyntax.type (JsCommon.type_of arg) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_1 arg)
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_array_is_array_1.

Definition historical_red_spec_call_array_is_array_2_branch :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (arg : JsSyntax.value) (l : JsSyntax.object_loc)
         (class : JsSyntax.class_name) (o : JsSyntax.out),
       @eq JsSyntax.value arg (JsSyntax.value_object l) ->
       @JsCommon.object_method JsSyntax.class_name JsSyntax.object_class_ S l
         class ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_2_3 class) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_1 arg) o
  := @JsPrettyRules.red_spec_call_array_is_array_2_branch.

Definition historical_red_spec_call_array_is_array_2 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (class : String.string),
       @eq String.string class
         (String.String
            (Ascii.Ascii true false false false false false true false)
            (String.String
               (Ascii.Ascii false true false false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false false false true true
                        false)
                     (String.String
                        (Ascii.Ascii true false false true true true true
                           false) String.EmptyString))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_2_3 class)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true))))
  := @JsPrettyRules.red_spec_call_array_is_array_2.

Definition historical_red_spec_call_array_is_array_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (class : JsSyntax.class_name),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_is_array_2_3 class)
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_bool false))))
  := @JsPrettyRules.red_spec_call_array_is_array_3.

Definition historical_red_spec_call_array_proto_to_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_to_string o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_array_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_array_proto_to_string.

Definition historical_red_spec_call_array_proto_to_string_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false true false true false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false true true true false true true
                           false) String.EmptyString))))) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_to_string_1 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_to_string
            (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_call_array_proto_to_string_1.

Definition historical_red_spec_call_array_proto_to_string_2_false :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out)
         (vfunc : JsSyntax.value),
       not (JsCommon.is_callable S' vfunc) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_object_proto_to_string
            (JsSyntax.value_object l) (@nil JsSyntax.value)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_to_string_1 l
            (JsSyntax.out_ter S' (JsSyntax.res_val vfunc))) o
  := @JsPrettyRules.red_spec_call_array_proto_to_string_2_false.

Definition historical_red_spec_call_array_proto_to_string_2_true :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out)
         (vfunc : JsSyntax.value) (func : JsSyntax.object_loc),
       JsCommon.is_callable S' vfunc ->
       @eq JsSyntax.value vfunc (JsSyntax.value_object func) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call func (JsSyntax.value_object l)
            (@nil JsSyntax.value)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_to_string_1 l
            (JsSyntax.out_ter S' (JsSyntax.res_val vfunc))) o
  := @JsPrettyRules.red_spec_call_array_proto_to_string_2_true.

Definition historical_red_spec_call_array_proto_join :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join o1 args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_array_proto_join vthis args) o
  := @JsPrettyRules.red_spec_call_array_proto_join.

Definition historical_red_spec_call_array_proto_join_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out)
         (args : list JsSyntax.value),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_1 l o1 args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join
            (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
            args) o
  := @JsPrettyRules.red_spec_call_array_proto_join_1.

Definition historical_red_spec_call_array_proto_join_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen : JsSyntax.value)
         (o : JsSyntax.out) (y : JsSyntax.specret BinNums.Z)
         (args : list JsSyntax.value),
       @JsPrettyRules.red_spec BinNums.Z S' C
         (JsPrettyInterm.spec_to_uint32 vlen) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_2 l y args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_1 l
            (JsSyntax.out_ter S' (JsSyntax.res_val vlen)) args) o
  := @JsPrettyRules.red_spec_call_array_proto_join_2.

Definition historical_red_spec_call_array_proto_join_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (o : JsSyntax.out) (args : list JsSyntax.value)
         (sep : JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value sep (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_3 l length sep) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_2 l
            (@JsSyntax.ret BinNums.Z S' length) args) o
  := @JsPrettyRules.red_spec_call_array_proto_join_3.

Definition historical_red_spec_call_array_proto_join_3_undef :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (o o1 : JsSyntax.out) (sep : JsSyntax.value),
       @eq JsSyntax.value sep (JsSyntax.value_prim JsSyntax.prim_undef) ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_string
                  (String.String
                     (Ascii.Ascii false false true true false true false
                        false) String.EmptyString)))) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_4 l length o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_3 l length sep) o
  := @JsPrettyRules.red_spec_call_array_proto_join_3_undef.

Definition historical_red_spec_call_array_proto_join_3_other :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (o o1 : JsSyntax.out) (sep : JsSyntax.value),
       not (@eq JsSyntax.value sep (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_to_string sep) o1 ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_4 l length o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_3 l length sep) o
  := @JsPrettyRules.red_spec_call_array_proto_join_3_other.

Definition historical_red_spec_call_array_proto_join_4 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (s : String.string),
       @eq BinNums.Z length BinNums.Z0 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_4 l length
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_string String.EmptyString))))
  := @JsPrettyRules.red_spec_call_array_proto_join_4.

Definition historical_red_spec_call_array_proto_join_5 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (sep : String.string) (o : JsSyntax.out)
         (y : JsSyntax.specret String.string),
       not (@eq BinNums.Z length BinNums.Z0) ->
       @JsPrettyRules.red_spec String.string S' C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj l BinNums.Z0) y ->
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_5 l length sep y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_4 l length
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string sep))))) o
  := @JsPrettyRules.red_spec_call_array_proto_join_5.

Definition historical_red_spec_call_array_proto_join_6 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (length : BinNums.Z)
         (sep s : String.string) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_elements l
            (BinNums.Zpos BinNums.xH) length sep s) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_5 l length sep
            (@JsSyntax.ret String.string S' s)) o
  := @JsPrettyRules.red_spec_call_array_proto_join_6.

Definition historical_red_spec_call_array_proto_join_elements_exit :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (k length : BinNums.Z)
         (sep sR : String.string),
       not
         (@LibOrder.lt BinNums.Z
            (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) k length) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements l k length sep
            sR)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string sR))))
  := @JsPrettyRules.red_spec_call_array_proto_join_elements_exit.

Definition historical_red_spec_call_array_proto_join_elements_continue :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (k length : BinNums.Z)
         (sep sR str : String.string) (o : JsSyntax.out),
       @LibOrder.lt BinNums.Z
         (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) k length ->
       @eq String.string str (String.append sR sep) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements_1 l k length sep
            str) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements l k length sep
            sR) o
  := @JsPrettyRules.red_spec_call_array_proto_join_elements_continue.

Definition historical_red_spec_call_array_proto_join_elements_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (k length : BinNums.Z)
         (sep str : String.string) (y : JsSyntax.specret String.string)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj l k) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements_2 l k length sep
            str y) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements_1 l k length sep
            str) o
  := @JsPrettyRules.red_spec_call_array_proto_join_elements_1.

Definition historical_red_spec_call_array_proto_join_elements_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (k length : BinNums.Z)
         (sep str next : String.string) (o : JsSyntax.out),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_call_array_proto_join_elements l
            (BinInt.Z.add k (BinNums.Zpos BinNums.xH)) length sep
            (String.append str next)) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_join_elements_2 l k length sep
            str (@JsSyntax.ret String.string S' next)) o
  := @JsPrettyRules.red_spec_call_array_proto_join_elements_2.

Definition historical_red_spec_call_array_proto_pop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (o o1 : JsSyntax.out)
         (args : list JsSyntax.value),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_array_proto_pop
            vthis args) o
  := @JsPrettyRules.red_spec_call_array_proto_pop.

Definition historical_red_spec_call_array_proto_pop_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_2 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_1
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         o
  := @JsPrettyRules.red_spec_call_array_proto_pop_1.

Definition historical_red_spec_call_array_proto_pop_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen : JsSyntax.value)
         (o : JsSyntax.out) (y : JsSyntax.specret BinNums.Z),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 vlen) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3 l y) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_2 l
            (JsSyntax.out_ter S (JsSyntax.res_val vlen))) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_2.

Definition historical_red_spec_call_array_proto_pop_3_empty :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_empty_1 l) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3 l
            (@JsSyntax.ret BinNums.Z S (LibInt.my_Z_of_nat O:BinNums.Z))) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_empty.

Definition historical_red_spec_call_array_proto_pop_3_empty_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))
            (JsSyntax.value_prim (JsSyntax.prim_number JsNumber.zero))
            JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_empty_2 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_empty_1 l) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_empty_1.

Definition historical_red_spec_call_array_proto_pop_3_empty_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (R : JsSyntax.res),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3_empty_2
            (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef)))
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_empty_2.

Definition historical_red_spec_call_array_proto_pop_3_nonempty :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (lenuint32 : BinNums.Z)
         (o : JsSyntax.out),
       not (@eq BinNums.Z lenuint32 (LibInt.my_Z_of_nat O)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_1 l lenuint32)
         o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3 l
            (@JsSyntax.ret BinNums.Z S lenuint32)) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty.

Definition historical_red_spec_call_array_proto_pop_3_nonempty_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (lenuint32 : BinNums.Z)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number
                  (JsNumber.of_int
                     (BinInt.Z.sub lenuint32 (BinNums.Zpos BinNums.xH))))))
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_2 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_1 l lenuint32)
         o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty_1.

Definition historical_red_spec_call_array_proto_pop_3_nonempty_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vindx : JsSyntax.prop_name)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_object_get l vindx) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_3 l
            (JsSyntax.value_prim (JsSyntax.prim_string vindx)) o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_2 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string vindx))))) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty_2.

Definition historical_red_spec_call_array_proto_pop_3_nonempty_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vindx : JsSyntax.prop_name)
         (velem : JsSyntax.value) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_delete_1 JsSyntax.builtin_delete_default
            l vindx JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_4 l
            (JsSyntax.value_prim (JsSyntax.prim_string vindx)) velem o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_3 l
            (JsSyntax.value_prim (JsSyntax.prim_string vindx))
            (JsSyntax.out_ter S (JsSyntax.res_val velem))) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty_3.

Definition historical_red_spec_call_array_proto_pop_3_nonempty_4 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vindx velem : JsSyntax.value)
         (o o1 : JsSyntax.out) (R : JsSyntax.res),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString)))))) vindx
            JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_5 velem o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_4 l vindx velem
            (JsSyntax.out_ter S R)) o
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty_4.

Definition historical_red_spec_call_array_proto_pop_3_nonempty_5 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (velem : JsSyntax.value) (R : JsSyntax.res),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_pop_3_nonempty_5 velem
            (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S (JsSyntax.res_val velem))
  := @JsPrettyRules.red_spec_call_array_proto_pop_3_nonempty_5.

Definition historical_red_spec_call_array_proto_push :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_object vthis) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_1 o1 args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_array_proto_push vthis args) o
  := @JsPrettyRules.red_spec_call_array_proto_push.

Definition historical_red_spec_call_array_proto_push_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_2 l args o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_1
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
            args) o
  := @JsPrettyRules.red_spec_call_array_proto_push_1.

Definition historical_red_spec_call_array_proto_push_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (vlen : JsSyntax.value) (y : JsSyntax.specret BinNums.Z)
         (o : JsSyntax.out),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 vlen) y ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_3 l args y) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_2 l args
            (JsSyntax.out_ter S (JsSyntax.res_val vlen))) o
  := @JsPrettyRules.red_spec_call_array_proto_push_2.

Definition historical_red_spec_call_array_proto_push_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (lenuint32 : BinNums.Z) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4 l args lenuint32) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_3 l args
            (@JsSyntax.ret BinNums.Z S lenuint32)) o
  := @JsPrettyRules.red_spec_call_array_proto_push_3.

Definition historical_red_spec_call_array_proto_push_4_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (lenuint32 : BinNums.Z)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_5 l
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int lenuint32)))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4 l
            (@nil JsSyntax.value) lenuint32) o
  := @JsPrettyRules.red_spec_call_array_proto_push_4_empty.

Definition historical_red_spec_call_array_proto_push_4_nonempty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (vs : list JsSyntax.value) (lenuint32 : BinNums.Z)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_1 l vs
            lenuint32 v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4 l
            (@cons JsSyntax.value v vs) lenuint32) o
  := @JsPrettyRules.red_spec_call_array_proto_push_4_nonempty.

Definition historical_red_spec_call_array_proto_push_4_nonempty_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (vs : list JsSyntax.value) (lenuint32 : BinNums.Z)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int lenuint32)))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_2 l vs
            lenuint32 v o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_1 l vs
            lenuint32 v) o
  := @JsPrettyRules.red_spec_call_array_proto_push_4_nonempty_1.

Definition historical_red_spec_call_array_proto_push_4_nonempty_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vindx : JsSyntax.prop_name)
         (v : JsSyntax.value) (vs : list JsSyntax.value)
         (lenuint32 : BinNums.Z) (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l vindx v JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_3 l vs
            lenuint32 v o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_2 l vs
            lenuint32 v
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string vindx))))) o
  := @JsPrettyRules.red_spec_call_array_proto_push_4_nonempty_2.

Definition historical_red_spec_call_array_proto_push_4_nonempty_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (vs : list JsSyntax.value) (lenuint32 : BinNums.Z)
         (o : JsSyntax.out) (R : JsSyntax.res),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_4 l vs
            (BinInt.Z.add lenuint32 (BinNums.Zpos BinNums.xH))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_4_nonempty_3 l vs
            lenuint32 v (JsSyntax.out_ter S R)) o
  := @JsPrettyRules.red_spec_call_array_proto_push_4_nonempty_3.

Definition historical_red_spec_call_array_proto_push_5 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vlen : JsSyntax.value)
         (o o1 : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_put l
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString)))))) vlen
            JsCommon.throw_true) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_6 vlen o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_array_proto_push_5 l vlen) o
  := @JsPrettyRules.red_spec_call_array_proto_push_5.

Definition historical_red_spec_call_array_proto_push_6 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vlen : JsSyntax.value) (R : JsSyntax.res),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_array_proto_push_6 vlen
            (JsSyntax.out_ter S R))
         (JsSyntax.out_ter S (JsSyntax.res_val vlen))
  := @JsPrettyRules.red_spec_call_array_proto_push_6.

Definition historical_red_spec_call_string_non_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (o o1 : JsSyntax.out)
         (v vthis : JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_string_non_empty o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_string vthis
            args) o
  := @JsPrettyRules.red_spec_call_string_non_empty.

Definition historical_red_spec_call_string_non_empty_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_string_non_empty
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))))
         (JsSyntax.out_ter S'
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_spec_call_string_non_empty_1.

Definition historical_red_spec_call_string_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_string vthis
            (@nil JsSyntax.value))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_string String.EmptyString))))
  := @JsPrettyRules.red_spec_call_string_empty.

Definition historical_red_spec_construct_string_non_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       not (@eq (list JsSyntax.value) args (@nil JsSyntax.value)) ->
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_string_1 v)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_string
            args) o
  := @JsPrettyRules.red_spec_construct_string_non_empty.

Definition historical_red_spec_construct_string_empty :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_string_2
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim
                     (JsSyntax.prim_string String.EmptyString))))) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_string
            (@nil JsSyntax.value)) o
  := @JsPrettyRules.red_spec_construct_string_empty.

Definition historical_red_spec_construct_string_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o' o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o' ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_string_2 o')
         o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_string_1 v)
         o
  := @JsPrettyRules.red_spec_construct_string_1.

Definition historical_red_spec_construct_string_2 :
       forall (S0 S S' S'' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (s : String.string)
         (O : JsSyntax.object),
       @eq JsSyntax.value (JsSyntax.object_proto_ O)
         (JsSyntax.value_object
            (JsSyntax.object_loc_prealloc JsSyntax.prealloc_string_proto)) ->
       @eq JsSyntax.class_name (JsSyntax.object_class_ O)
         (String.String
            (Ascii.Ascii true true false false true false true false)
            (String.String
               (Ascii.Ascii false false true false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false true true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true false false true true
                              false) String.EmptyString)))))) ->
       @eq bool (JsSyntax.object_extensible_ O) true ->
       @eq (option JsSyntax.value) (JsSyntax.object_prim_value_ O)
         (@Some JsSyntax.value
            (JsSyntax.value_prim (JsSyntax.prim_string s):JsSyntax.value)) ->
       @eq JsSyntax.builtin_get_own_prop (JsSyntax.object_get_own_prop_ O)
         JsSyntax.builtin_get_own_prop_string ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsCommon.object_set_property S' l
         (String.String
            (Ascii.Ascii false false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true true false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii false false false true false true
                              true false) String.EmptyString))))))
         (JsSyntax.attributes_data_of
            (JsCommon.attributes_data_intro_constant
               (JsSyntax.value_prim
                  (JsSyntax.prim_number
                     (JsNumber.of_int (LibInt.my_Z_of_nat (String.length s)))))))
         S'' ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_construct_string_2
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))))
         (JsSyntax.out_ter S'' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_construct_string_2.

Definition historical_red_spec_call_string_proto_to_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_value_of vthis args) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_string_proto_to_string.

Definition historical_red_spec_call_string_proto_value_of_prim_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       @eq JsSyntax.type (JsCommon.type_of vthis) JsSyntax.type_string ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_value_of vthis args)
         (JsSyntax.out_ter S (JsSyntax.res_val vthis))
  := @JsPrettyRules.red_spec_call_string_proto_value_of_prim_string.

Definition historical_red_spec_call_string_proto_value_of_obj_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (args : list JsSyntax.value),
       JsCommon.object_class S l
         (String.String
            (Ascii.Ascii true true false false true false true false)
            (String.String
               (Ascii.Ascii false false true false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false true true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true false false true true
                              false) String.EmptyString)))))) ->
       JsCommon.object_prim_value S l v ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_value_of
            (JsSyntax.value_object l) args)
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_call_string_proto_value_of_obj_string.

Definition historical_red_spec_call_string_proto_value_of_obj_other :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       not
         (JsCommon.object_class S l
            (String.String
               (Ascii.Ascii true true false false true false true false)
               (String.String
                  (Ascii.Ascii false false true false true true true false)
                  (String.String
                     (Ascii.Ascii false true false false true true true false)
                     (String.String
                        (Ascii.Ascii true false false true false true true
                           false)
                        (String.String
                           (Ascii.Ascii false true true true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true true false false true
                                 true false) String.EmptyString))))))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_value_of
            (JsSyntax.value_object l) args) o
  := @JsPrettyRules.red_spec_call_string_proto_value_of_obj_other.

Definition historical_red_spec_call_string_proto_value_of_bad_type :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of vthis) JsSyntax.type_string) ->
       not (@eq JsSyntax.type (JsCommon.type_of vthis) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_string_proto_value_of vthis args) o
  := @JsPrettyRules.red_spec_call_string_proto_value_of_bad_type.

Definition historical_red_spec_call_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_boolean v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_bool vthis args)
         o
  := @JsPrettyRules.red_spec_call_bool.

Definition historical_red_spec_construct_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o o1 : JsSyntax.out)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_boolean v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_bool_1 o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_bool args)
         o
  := @JsPrettyRules.red_spec_construct_bool.

Definition historical_red_spec_construct_bool_1 :
       JsSyntax.object ->
       forall (l : JsSyntax.object_loc) (b : bool)
         (S' S S0 : JsSyntax.state) (C : JsSyntax.execution_ctx),
       let O1 :=
         JsCommon.object_new
           (JsSyntax.value_object
              (JsSyntax.object_loc_prealloc JsSyntax.prealloc_bool_proto))
           (String.String
              (Ascii.Ascii false true false false false false true false)
              (String.String
                 (Ascii.Ascii true true true true false true true false)
                 (String.String
                    (Ascii.Ascii true true true true false true true false)
                    (String.String
                       (Ascii.Ascii false false true true false true true
                          false)
                       (String.String
                          (Ascii.Ascii true false true false false true true
                             false)
                          (String.String
                             (Ascii.Ascii true false false false false true
                                true false)
                             (String.String
                                (Ascii.Ascii false true true true false true
                                   true false) String.EmptyString))))))) in
       let O0 :=
         JsSyntaxAux.object_with_primitive_value O1
           (JsSyntax.value_prim (JsSyntax.prim_bool b)) in
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O0) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_construct_bool_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b)))))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_construct_bool_1.

Definition historical_red_spec_call_bool_proto_to_string_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (s : String.string) (o : JsSyntax.out) (b : bool),
       JsCommon.value_viewable_as
         (String.String
            (Ascii.Ascii false true false false false false true false)
            (String.String
               (Ascii.Ascii true true true true false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii false true true true false true
                                 true false) String.EmptyString))))))) S
         vthis (JsSyntax.prim_bool b) ->
       @eq String.string s (JsPreliminary.convert_bool_to_string b) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_bool_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_bool_proto_to_string_bool.

Definition historical_red_spec_call_bool_proto_to_string_not_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       (forall b : bool,
        not
          (JsCommon.value_viewable_as
             (String.String
                (Ascii.Ascii false true false false false false true false)
                (String.String
                   (Ascii.Ascii true true true true false true true false)
                   (String.String
                      (Ascii.Ascii true true true true false true true false)
                      (String.String
                         (Ascii.Ascii false false true true false true true
                            false)
                         (String.String
                            (Ascii.Ascii true false true false false true
                               true false)
                            (String.String
                               (Ascii.Ascii true false false false false true
                                  true false)
                               (String.String
                                  (Ascii.Ascii false true true true false
                                     true true false) String.EmptyString)))))))
             S vthis (JsSyntax.prim_bool b))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_bool_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_bool_proto_to_string_not_bool.

Definition historical_red_spec_call_bool_proto_value_of_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (b : bool),
       JsCommon.value_viewable_as
         (String.String
            (Ascii.Ascii false true false false false false true false)
            (String.String
               (Ascii.Ascii true true true true false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii false true true true false true
                                 true false) String.EmptyString))))))) S
         vthis (JsSyntax.prim_bool b) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_bool_proto_value_of vthis args)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool b))))
  := @JsPrettyRules.red_spec_call_bool_proto_value_of_bool.

Definition historical_red_spec_call_bool_proto_value_of_not_bool :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       (forall b : bool,
        not
          (JsCommon.value_viewable_as
             (String.String
                (Ascii.Ascii false true false false false false true false)
                (String.String
                   (Ascii.Ascii true true true true false true true false)
                   (String.String
                      (Ascii.Ascii true true true true false true true false)
                      (String.String
                         (Ascii.Ascii false false true true false true true
                            false)
                         (String.String
                            (Ascii.Ascii true false true false false true
                               true false)
                            (String.String
                               (Ascii.Ascii true false false false false true
                                  true false)
                               (String.String
                                  (Ascii.Ascii false true true true false
                                     true true false) String.EmptyString)))))))
             S vthis (JsSyntax.prim_bool b))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_bool_proto_value_of vthis args) o
  := @JsPrettyRules.red_spec_call_bool_proto_value_of_not_bool.

Definition historical_red_spec_call_number_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_number vthis
            (@nil JsSyntax.value))
         (JsSyntax.out_ter S
            (JsSyntax.res_val
               (JsSyntax.value_prim (JsSyntax.prim_number JsNumber.zero))))
  := @JsPrettyRules.red_spec_call_number_nil.

Definition historical_red_spec_call_number_not_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       not (@eq (list JsSyntax.value) args (@nil JsSyntax.value)) ->
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_number vthis
            args) o
  := @JsPrettyRules.red_spec_call_number_not_nil.

Definition historical_red_spec_construct_number_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_number_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number JsNumber.zero)))))
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_number
            (@nil JsSyntax.value)) o
  := @JsPrettyRules.red_spec_construct_number_nil.

Definition historical_red_spec_construct_number_not_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o o1 : JsSyntax.out)
         (args : list JsSyntax.value),
       not (@eq (list JsSyntax.value) args (@nil JsSyntax.value)) ->
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_construct_number_1 o1)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_number
            args) o
  := @JsPrettyRules.red_spec_construct_number_not_nil.

Definition historical_red_spec_construct_number_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (S' : JsSyntax.state),
       JsSyntax.object ->
       forall (l : JsSyntax.object_loc) (n : JsNumber.number),
       let O1 :=
         JsCommon.object_new
           (JsSyntax.value_object
              (JsSyntax.object_loc_prealloc JsSyntax.prealloc_number_proto))
           (String.String
              (Ascii.Ascii false true true true false false true false)
              (String.String
                 (Ascii.Ascii true false true false true true true false)
                 (String.String
                    (Ascii.Ascii true false true true false true true false)
                    (String.String
                       (Ascii.Ascii false true false false false true true
                          false)
                       (String.String
                          (Ascii.Ascii true false true false false true true
                             false)
                          (String.String
                             (Ascii.Ascii false true false false true true
                                true false) String.EmptyString)))))) in
       let O0 :=
         JsSyntaxAux.object_with_primitive_value O1
           (JsSyntax.value_prim (JsSyntax.prim_number n)) in
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O0) ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_construct_number_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_construct_number_1.

Definition historical_red_spec_call_number_proto_value_of_number :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (n : JsNumber.number),
       JsCommon.value_viewable_as
         (String.String
            (Ascii.Ascii false true true true false false true false)
            (String.String
               (Ascii.Ascii true false true false true true true false)
               (String.String
                  (Ascii.Ascii true false true true false true true false)
                  (String.String
                     (Ascii.Ascii false true false false false true true
                        false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false true false false true true true
                              false) String.EmptyString)))))) S vthis
         (JsSyntax.prim_number n) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_number_proto_value_of vthis args)
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_number n))))
  := @JsPrettyRules.red_spec_call_number_proto_value_of_number.

Definition historical_red_spec_call_number_proto_value_of_not_number :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vthis : JsSyntax.value) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       (forall n : JsNumber.number,
        not
          (JsCommon.value_viewable_as
             (String.String
                (Ascii.Ascii false true true true false false true false)
                (String.String
                   (Ascii.Ascii true false true false true true true false)
                   (String.String
                      (Ascii.Ascii true false true true false true true false)
                      (String.String
                         (Ascii.Ascii false true false false false true true
                            false)
                         (String.String
                            (Ascii.Ascii true false true false false true
                               true false)
                            (String.String
                               (Ascii.Ascii false true false false true true
                                  true false) String.EmptyString)))))) S
             vthis (JsSyntax.prim_number n))) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_number_proto_value_of vthis args) o
  := @JsPrettyRules.red_spec_call_number_proto_value_of_not_number.

Definition historical_red_spec_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc
                  (JsSyntax.prealloc_native_error_proto ne)))
            (JsSyntax.value_prim JsSyntax.prim_undef)) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error_1 o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error ne) o
  := @JsPrettyRules.red_spec_error.

Definition historical_red_spec_error_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc),
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_error_1
            (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l))))
         (JsSyntax.out_ter S
            (JsSyntax.res_throw
               (JsSyntax.resvalue_value (JsSyntax.value_object l))))
  := @JsPrettyRules.red_spec_error_1.

Definition historical_red_spec_error_or_cst_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error) (v : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error ne) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst true ne v) o
  := @JsPrettyRules.red_spec_error_or_cst_true.

Definition historical_red_spec_error_or_cst_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error) (v : JsSyntax.value),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_cst false ne v)
         (JsSyntax.out_ter S (JsSyntax.res_val v))
  := @JsPrettyRules.red_spec_error_or_cst_false.

Definition historical_red_spec_error_or_void_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error ne) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error_or_void true ne)
         o
  := @JsPrettyRules.red_spec_error_or_void_true.

Definition historical_red_spec_error_or_void_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error_or_void false ne)
         (JsSyntax.out_void S)
  := @JsPrettyRules.red_spec_error_or_void_false.

Definition historical_red_spec_build_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (O : JsSyntax.object) (vproto vmsg : JsSyntax.value)
         (l : JsSyntax.object_loc) (S' : JsSyntax.state)
         (o : JsSyntax.out),
       @eq JsSyntax.object O
         (JsCommon.object_new vproto
            (String.String
               (Ascii.Ascii true false true false false false true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii false true false false true true true false)
                     (String.String
                        (Ascii.Ascii true true true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii false true false false true true true
                              false) String.EmptyString)))))) ->
       @eq (prod JsSyntax.object_loc JsSyntax.state)
         (@pair JsSyntax.object_loc JsSyntax.state l S')
         (JsCommon.object_alloc S O) ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_build_error_1 l vmsg)
         o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error vproto vmsg) o
  := @JsPrettyRules.red_spec_build_error.

Definition historical_red_spec_build_error_1_no_msg :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vmsg : JsSyntax.value),
       @eq JsSyntax.value vmsg (JsSyntax.value_prim JsSyntax.prim_undef) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_build_error_1 l vmsg)
         (JsSyntax.out_ter S (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_build_error_1_no_msg.

Definition historical_red_spec_build_error_1_msg :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (vmsg : JsSyntax.value)
         (o1 o : JsSyntax.out),
       not
         (@eq JsSyntax.value vmsg (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string vmsg) o1 ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_build_error_2 l o1) o ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_build_error_1 l vmsg)
         o
  := @JsPrettyRules.red_spec_build_error_1_msg.

Definition historical_red_spec_build_error_2 :
       forall (S0 S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (smsg : JsSyntax.value),
       JsCommon.object_set_property S l
         (String.String
            (Ascii.Ascii true false true true false true true false)
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii true true false false true true true false)
                  (String.String
                     (Ascii.Ascii true true false false true true true false)
                     (String.String
                        (Ascii.Ascii true false false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true true true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii true false true false false true
                                 true false) String.EmptyString)))))))
         (JsSyntax.attributes_data_of
            (JsSyntax.attributes_data_intro smsg true false true)) S' ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_build_error_2 l
            (JsSyntax.out_ter S (JsSyntax.res_val smsg)))
         (JsSyntax.out_ter S' (JsSyntax.res_val (JsSyntax.value_object l)))
  := @JsPrettyRules.red_spec_build_error_2.

Definition historical_red_spec_call_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (vthis : JsSyntax.value)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_error_proto))
            v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc JsSyntax.prealloc_error vthis
            args) o
  := @JsPrettyRules.red_spec_call_error.

Definition historical_red_spec_construct_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc JsSyntax.prealloc_error_proto))
            v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc JsSyntax.prealloc_error args)
         o
  := @JsPrettyRules.red_spec_construct_error.

Definition historical_red_spec_call_error_proto_to_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (args : list JsSyntax.value) (vthis : JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_1 vthis) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            JsSyntax.prealloc_error_proto_to_string vthis args) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string.

Definition historical_red_spec_call_error_proto_to_string_1_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_error JsSyntax.native_error_type) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_1 v) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_1_not_object.

Definition historical_red_spec_call_error_proto_to_string_1_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false true true true false true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii true false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false false true true
                           false) String.EmptyString))))) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_2 l o1) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_1
            (JsSyntax.value_object l)) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_1_object.

Definition historical_red_spec_call_error_proto_to_string_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_3 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim
                     (JsSyntax.prim_string
                        (String.String
                           (Ascii.Ascii true false true false false false
                              true false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true false false true
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true true true true false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii false true false false
                                          true true true false)
                                       String.EmptyString)))))))))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_2 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef))))
         o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_2_undef.

Definition historical_red_spec_call_error_proto_to_string_2_not_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (o1 o : JsSyntax.out),
       not (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_3 l o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_2 l
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_2_not_undef.

Definition historical_red_spec_call_error_proto_to_string_3 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname : String.string)
         (o1 o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii true true false false true true true false)
                     (String.String
                        (Ascii.Ascii true true false false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii true true true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false false
                                    true true false) String.EmptyString))))))))
         o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_4 l sname o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_3 l
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string sname))))) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_3.

Definition historical_red_spec_call_error_proto_to_string_4_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname : String.string)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_5 l sname
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim
                     (JsSyntax.prim_string String.EmptyString))))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_4 l sname
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef))))
         o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_4_undef.

Definition historical_red_spec_call_error_proto_to_string_4_not_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname : String.string)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       not (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_5 l sname o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_4 l sname
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_4_not_undef.

Definition historical_red_spec_call_error_proto_to_string_5_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname : String.string)
         (o : JsSyntax.out),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_6 l sname
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim
                     (JsSyntax.prim_string String.EmptyString))))) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_5 l sname
            (JsSyntax.out_ter S
               (JsSyntax.res_val (JsSyntax.value_prim JsSyntax.prim_undef))))
         o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_5_undef.

Definition historical_red_spec_call_error_proto_to_string_5_not_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname : String.string)
         (v : JsSyntax.value) (o1 o : JsSyntax.out),
       not (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef)) ->
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_string v) o1 ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_error_proto_to_string_6 l sname o1) o ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_5 l sname
            (JsSyntax.out_ter S (JsSyntax.res_val v))) o
  := @JsPrettyRules.red_spec_call_error_proto_to_string_5_not_undef.

Definition historical_red_spec_call_error_proto_to_string_6 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (sname smsg s : String.string),
       @eq String.string s
         match
           LibLogic.classicT (@eq String.string sname String.EmptyString)
           return String.string
         with
         | left _ => smsg
         | right _ =>
             match
               LibLogic.classicT (@eq String.string smsg String.EmptyString)
               return String.string
             with
             | left _ => sname
             | right _ =>
                 Shared.string_concat
                   (Shared.string_concat sname
                      (String.String
                         (Ascii.Ascii false true false true true true false
                            false)
                         (String.String
                            (Ascii.Ascii false false false false false true
                               false false) String.EmptyString))) smsg
             end
         end ->
       JsPrettyRules.red_expr S0 C
         (JsPrettyInterm.spec_call_error_proto_to_string_6 l sname
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string smsg)))))
         (JsSyntax.out_ter S
            (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_string s))))
  := @JsPrettyRules.red_spec_call_error_proto_to_string_6.

Definition historical_red_spec_call_native_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (ne : JsSyntax.native_error)
         (vthis : JsSyntax.value) (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc
                  (JsSyntax.prealloc_native_error_proto ne))) v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc
            (JsSyntax.prealloc_native_error ne) vthis args) o
  := @JsPrettyRules.red_spec_call_native_error.

Definition historical_red_spec_construct_native_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o : JsSyntax.out) (ne : JsSyntax.native_error)
         (args : list JsSyntax.value),
       JsPrettyInterm.arguments_from args
         (@cons JsSyntax.value v (@nil JsSyntax.value)) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_build_error
            (JsSyntax.value_object
               (JsSyntax.object_loc_prealloc
                  (JsSyntax.prealloc_native_error_proto ne))) v) o ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc
            (JsSyntax.prealloc_native_error ne) args) o
  := @JsPrettyRules.red_spec_construct_native_error.

Definition historical_red_spec_construct_implementation :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (B : JsSyntax.prealloc) (args : list JsSyntax.value)
         (o : JsSyntax.out),
       JsPrettyInterm.implementation_prealloc B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_construct_prealloc B args) o
  := @JsPrettyRules.red_spec_construct_implementation.

Definition historical_red_spec_call_implementation :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (B : JsSyntax.prealloc) (vthis : JsSyntax.value)
         (args : list JsSyntax.value) (o : JsSyntax.out),
       JsPrettyInterm.implementation_prealloc B ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_call_prealloc B vthis args) o
  := @JsPrettyRules.red_spec_call_implementation.

Definition historical_red_spec_abort :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (exts : JsPrettyInterm.ext_spec) (T : Type)
         (o : JsSyntax.out),
       @eq (option JsSyntax.out) (JsPrettyInterm.out_of_ext_spec exts)
         (@Some JsSyntax.out o) ->
       JsPrettyInterm.abort o ->
       not (JsPrettyInterm.abort_intercepted_spec exts) ->
       @JsPrettyRules.red_spec T S C exts (@JsSyntax.specret_out T o)
  := @JsPrettyRules.red_spec_abort.

Definition historical_red_spec_to_int32 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o1 : JsSyntax.out)
         (y : JsSyntax.specret BinNums.Z),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_int32_1 o1) y ->
       @JsPrettyRules.red_spec BinNums.Z S C (JsPrettyInterm.spec_to_int32 v)
         y
  := @JsPrettyRules.red_spec_to_int32.

Definition historical_red_spec_to_int32_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (n : JsNumber.number),
       @JsPrettyRules.red_spec BinNums.Z S0 C
         (JsPrettyInterm.spec_to_int32_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (@JsSyntax.ret BinNums.Z S (JsNumber.to_int32 n))
  := @JsPrettyRules.red_spec_to_int32_1.

Definition historical_red_spec_to_uint32 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (o1 : JsSyntax.out)
         (y : JsSyntax.specret BinNums.Z),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_to_number v) o1 ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32_1 o1) y ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_uint32 v) y
  := @JsPrettyRules.red_spec_to_uint32.

Definition historical_red_spec_to_uint32_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (n : JsNumber.number),
       @JsPrettyRules.red_spec BinNums.Z S0 C
         (JsPrettyInterm.spec_to_uint32_1
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n)))))
         (@JsSyntax.ret BinNums.Z S (JsNumber.to_uint32 n))
  := @JsPrettyRules.red_spec_to_uint32_1.

Definition historical_red_spec_convert_twice :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ex1 ex2 : JsPrettyInterm.ext_expr) (o1 : JsSyntax.out)
         (y : JsSyntax.specret (prod JsSyntax.value JsSyntax.value)),
       JsPrettyRules.red_expr S C ex1 o1 ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice_1 o1 ex2) y ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice ex1 ex2) y
  := @JsPrettyRules.red_spec_convert_twice.

Definition historical_red_spec_convert_twice_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 : JsSyntax.value) (ex2 : JsPrettyInterm.ext_expr)
         (o2 : JsSyntax.out)
         (y : JsSyntax.specret (prod JsSyntax.value JsSyntax.value)),
       JsPrettyRules.red_expr S C ex2 o2 ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S C
         (JsPrettyInterm.spec_convert_twice_2 v1 o2) y ->
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S0 C
         (JsPrettyInterm.spec_convert_twice_1
            (JsSyntax.out_ter S (JsSyntax.res_val v1)) ex2) y
  := @JsPrettyRules.red_spec_convert_twice_1.

Definition historical_red_spec_convert_twice_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v1 v2 : JsSyntax.value),
       @JsPrettyRules.red_spec (prod JsSyntax.value JsSyntax.value) S0 C
         (JsPrettyInterm.spec_convert_twice_2 v1
            (JsSyntax.out_ter S (JsSyntax.res_val v2)))
         (@JsSyntax.ret (prod JsSyntax.value JsSyntax.value) S
            (@pair JsSyntax.value JsSyntax.value v1 v2))
  := @JsPrettyRules.red_spec_convert_twice_2.

Definition historical_red_spec_expr_get_value_conv :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (K : JsSyntax.value -> JsPrettyInterm.ext_expr)
         (y y1 : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv_1 K y1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_conv K e) y
  := @JsPrettyRules.red_spec_expr_get_value_conv.

Definition historical_red_spec_expr_get_value_conv_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (K : JsSyntax.value -> JsPrettyInterm.ext_expr)
         (v : JsSyntax.value) (o1 : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.value),
       JsPrettyRules.red_expr S C (K v) o1 ->
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_expr_get_value_conv_2 o1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_expr_get_value_conv_1 K
            (@JsSyntax.ret JsSyntax.value S v)) y
  := @JsPrettyRules.red_spec_expr_get_value_conv_1.

Definition historical_red_spec_expr_get_value_conv_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_expr_get_value_conv_2
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (JsPrettyInterm.vret S v)
  := @JsPrettyRules.red_spec_expr_get_value_conv_2.

Definition historical_red_spec_list_expr :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (es : list JsSyntax.expr)
         (y : JsSyntax.specret (list JsSyntax.value)),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr_1 (@nil JsSyntax.value) es) y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr es) y
  := @JsPrettyRules.red_spec_list_expr.

Definition historical_red_spec_list_expr_1_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vs : list JsSyntax.value),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr_1 vs (@nil JsSyntax.expr))
         (@JsSyntax.ret (list JsSyntax.value) S vs)
  := @JsPrettyRules.red_spec_list_expr_1_nil.

Definition historical_red_spec_list_expr_1_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (vs : list JsSyntax.value) (es : list JsSyntax.expr)
         (e : JsSyntax.expr) (y1 : JsSyntax.specret JsSyntax.value)
         (y : JsSyntax.specret (list JsSyntax.value)),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y1 ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr_2 vs y1 es) y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr_1 vs (@cons JsSyntax.expr e es)) y
  := @JsPrettyRules.red_spec_list_expr_1_cons.

Definition historical_red_spec_list_expr_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (vs : list JsSyntax.value)
         (es : list JsSyntax.expr)
         (y : JsSyntax.specret (list JsSyntax.value)),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_list_expr_1
            (@LibList.append JsSyntax.value vs
               (@cons JsSyntax.value v (@nil JsSyntax.value))) es) y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S0 C
         (JsPrettyInterm.spec_list_expr_2 vs
            (@JsSyntax.ret JsSyntax.value S v) es) y
  := @JsPrettyRules.red_spec_list_expr_2.

Definition historical_red_spec_to_descriptor_not_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (y : JsSyntax.specret JsSyntax.descriptor),
       not (@eq JsSyntax.type (JsCommon.type_of v) JsSyntax.type_object) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_error_spec JsSyntax.native_error_type) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor v) y
  := @JsPrettyRules.red_spec_to_descriptor_not_object.

Definition historical_red_spec_to_descriptor_object :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @eq JsSyntax.descriptor Desc JsCommon.descriptor_intro_empty ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_1a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor (JsSyntax.value_object l)) y
  := @JsPrettyRules.red_spec_to_descriptor_object.

Definition historical_red_spec_to_descriptor_1a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true false true false true true true false)
                     (String.String
                        (Ascii.Ascii true false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false false false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii false true false false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii false false true true
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii true false true false
                                             false true true false)
                                          String.EmptyString))))))))))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_1b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_1a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_1a.

Definition historical_red_spec_to_descriptor_1b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_2a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_1b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_1b_false.

Definition historical_red_spec_to_descriptor_1b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true false true false false true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true false true false true true true false)
                     (String.String
                        (Ascii.Ascii true false true true false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false)
                           (String.String
                              (Ascii.Ascii false true false false true true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false false false false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii false true false false false
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii false false true true
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii true false true false
                                             false true true false)
                                          String.EmptyString))))))))))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_1c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_1b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_1b_true.

Definition historical_red_spec_to_descriptor_1c :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (b : bool) (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @eq bool b (JsPreliminary.convert_value_to_boolean v) ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_enumerable Desc (@Some bool b)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_2a l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_1c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_1c.

Definition historical_red_spec_to_descriptor_2a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii false true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false false false
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false true false false
                                             false true true false)
                                          (String.String
                                             (Ascii.Ascii false false true
                                                true false true true false)
                                             (String.String
                                                (Ascii.Ascii true false true
                                                  false false true true false)
                                                String.EmptyString)))))))))))))
         o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_2b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_2a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_2a.

Definition historical_red_spec_to_descriptor_2b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_3a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_2b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_2b_false.

Definition historical_red_spec_to_descriptor_2b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true true false false false true true false)
               (String.String
                  (Ascii.Ascii true true true true false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii false true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true true false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true false true false true true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true false false true
                                       true true false)
                                    (String.String
                                       (Ascii.Ascii true false false false
                                          false true true false)
                                       (String.String
                                          (Ascii.Ascii false true false false
                                             false true true false)
                                          (String.String
                                             (Ascii.Ascii false false true
                                                true false true true false)
                                             (String.String
                                                (Ascii.Ascii true false true
                                                  false false true true false)
                                                String.EmptyString)))))))))))))
         o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_2c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_2b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_2b_true.

Definition historical_red_spec_to_descriptor_2c :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (b : bool) (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @eq bool b (JsPreliminary.convert_value_to_boolean v) ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_configurable Desc (@Some bool b)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_3a l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_2c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_2c.

Definition historical_red_spec_to_descriptor_3a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii false true true false true true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false) String.EmptyString)))))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_3b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_3a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_3a.

Definition historical_red_spec_to_descriptor_3b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_4a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_3b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_3b_false.

Definition historical_red_spec_to_descriptor_3b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii false true true false true true true false)
               (String.String
                  (Ascii.Ascii true false false false false true true false)
                  (String.String
                     (Ascii.Ascii false false true true false true true false)
                     (String.String
                        (Ascii.Ascii true false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false true false false true true
                              false) String.EmptyString)))))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_3c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_3b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_3b_true.

Definition historical_red_spec_to_descriptor_3c :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_value Desc (@Some JsSyntax.value v)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_4a l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_3c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_3c.

Definition historical_red_spec_to_descriptor_4a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii true true true false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii false true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false false true true false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true false true false false
                                       true true false) String.EmptyString)))))))))
         o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_4b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_4a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_4a.

Definition historical_red_spec_to_descriptor_4b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_5a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_4b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_4b_false.

Definition historical_red_spec_to_descriptor_4b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true true true false true true true false)
               (String.String
                  (Ascii.Ascii false true false false true true true false)
                  (String.String
                     (Ascii.Ascii true false false true false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false false false true
                              true false)
                           (String.String
                              (Ascii.Ascii false true false false false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false false true true false
                                    true true false)
                                 (String.String
                                    (Ascii.Ascii true false true false false
                                       true true false) String.EmptyString)))))))))
         o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_4c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_4b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_4b_true.

Definition historical_red_spec_to_descriptor_4c :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (b : bool) (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @eq bool b (JsPreliminary.convert_value_to_boolean v) ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_writable Desc (@Some bool b)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_5a l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_4c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_4c.

Definition historical_red_spec_to_descriptor_5a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii true true true false false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_5b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_5a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_5a.

Definition historical_red_spec_to_descriptor_5b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_6a l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_5b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_5b_false.

Definition historical_red_spec_to_descriptor_5b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true true true false false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_5c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_5b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_5b_true.

Definition historical_red_spec_to_descriptor_5c_error :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       and (@eq Prop (JsCommon.is_callable S v) (LibReflect.istrue false))
         (not
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_error_spec JsSyntax.native_error_type) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_5c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_5c_error.

Definition historical_red_spec_to_descriptor_5c_ok :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       not
         (and (@eq Prop (JsCommon.is_callable S v) (LibReflect.istrue false))
            (not
               (@eq JsSyntax.value v
                  (JsSyntax.value_prim JsSyntax.prim_undef)))) ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_get Desc (@Some JsSyntax.value v)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_6a l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_5c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_5c_ok.

Definition historical_red_spec_to_descriptor_6a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_has_prop l
            (String.String
               (Ascii.Ascii true true false false true true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_6b o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_6a l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_6a.

Definition historical_red_spec_to_descriptor_6b_false :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_7 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_6b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false)))) l Desc)
         y
  := @JsPrettyRules.red_spec_to_descriptor_6b_false.

Definition historical_red_spec_to_descriptor_6b_true :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (o1 : JsSyntax.out) (l : JsSyntax.object_loc)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l
            (String.String
               (Ascii.Ascii true true false false true true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false false true false true true true false)
                     String.EmptyString)))) o1 ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_6c o1 l Desc) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_6b
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_6b_true.

Definition historical_red_spec_to_descriptor_6c_error :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       and (@eq Prop (JsCommon.is_callable S v) (LibReflect.istrue false))
         (not
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_error_spec JsSyntax.native_error_type) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_6c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_6c_error.

Definition historical_red_spec_to_descriptor_6c_ok :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (Desc Desc' : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       not
         (and (@eq Prop (JsCommon.is_callable S v) (LibReflect.istrue false))
            (not
               (@eq JsSyntax.value v
                  (JsSyntax.value_prim JsSyntax.prim_undef)))) ->
       @eq JsSyntax.descriptor Desc'
         (JsSyntaxAux.descriptor_with_set Desc (@Some JsSyntax.value v)) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_7 l Desc') y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S0 C
         (JsPrettyInterm.spec_to_descriptor_6c
            (JsSyntax.out_ter S (JsSyntax.res_val v)) l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_6c_ok.

Definition historical_red_spec_to_descriptor_7_error :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor)
         (y : JsSyntax.specret JsSyntax.descriptor),
       JsCommon.descriptor_inconsistent Desc ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_error_spec JsSyntax.native_error_type) y ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_7 l Desc) y
  := @JsPrettyRules.red_spec_to_descriptor_7_error.

Definition historical_red_spec_to_descriptor_7_ok :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (Desc : JsSyntax.descriptor),
       not (JsCommon.descriptor_inconsistent Desc) ->
       @JsPrettyRules.red_spec JsSyntax.descriptor S C
         (JsPrettyInterm.spec_to_descriptor_7 l Desc)
         (@JsSyntax.ret JsSyntax.descriptor S Desc)
  := @JsPrettyRules.red_spec_to_descriptor_7_ok.

Definition historical_red_spec_object_get_own_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (B : JsSyntax.builtin_get_own_prop)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method JsSyntax.builtin_get_own_prop
         JsSyntax.object_get_own_prop_ S l B ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1 B l x) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y
  := @JsPrettyRules.red_spec_object_get_own_prop.

Definition historical_red_spec_object_get_own_prop_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (Ao : option JsSyntax.attributes)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       JsCommon.object_property S l x Ao ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_2 l x Ao) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1
            JsSyntax.builtin_get_own_prop_default l x) y
  := @JsPrettyRules.red_spec_object_get_own_prop_1_default.

Definition historical_red_spec_object_get_own_prop_2_none :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_2 l x
            (@None JsSyntax.attributes))
         (JsPrettyInterm.dret S JsSyntax.full_descriptor_undef)
  := @JsPrettyRules.red_spec_object_get_own_prop_2_none.

Definition historical_red_spec_object_get_own_prop_2_some_data :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_2 l x
            (@Some JsSyntax.attributes A))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            (JsSyntax.full_descriptor_some A))
  := @JsPrettyRules.red_spec_object_get_own_prop_2_some_data.

Definition historical_red_spec_object_get_own_prop_args_obj :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (y y1 : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1
            JsSyntax.builtin_get_own_prop_default l x) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_1 l x y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1
            JsSyntax.builtin_get_own_prop_args_obj l x) y
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj.

Definition historical_red_spec_object_get_own_prop_args_obj_1_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_args_obj_get_own_prop_1 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            JsSyntax.full_descriptor_undef)
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_1_undef.

Definition historical_red_spec_object_get_own_prop_args_obj_1_attrs :
       forall (lmap : JsSyntax.object_loc) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (A : JsSyntax.attributes)
         (y y1 : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method (option JsSyntax.object_loc)
         JsSyntax.object_parameter_map_ S l (@Some JsSyntax.object_loc lmap) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop lmap x) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_2 l x lmap
            (JsSyntax.full_descriptor_some A) y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_args_obj_get_own_prop_1 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A))) y
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_1_attrs.

Definition historical_red_spec_object_get_own_prop_args_obj_2_attrs :
       forall (o1 : JsSyntax.out) (S0 S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (l : JsSyntax.object_loc)
         (x : JsSyntax.prop_name) (lmap : JsSyntax.object_loc)
         (A Amap : JsSyntax.attributes)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       JsPrettyRules.red_expr S0 C (JsPrettyInterm.spec_object_get lmap x) o1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_args_obj_get_own_prop_3
            (JsSyntax.full_descriptor_some A) o1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_2 l x lmap
            (JsSyntax.full_descriptor_some A)
            (@JsSyntax.ret JsSyntax.full_descriptor S0
               (JsSyntax.full_descriptor_some Amap))) y
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_2_attrs.

Definition historical_red_spec_object_get_own_prop_args_obj_3 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (Ad : JsSyntax.attributes_data) (S' : JsSyntax.state)
         (v : JsSyntax.value) (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S' C
         (JsPrettyInterm.spec_args_obj_get_own_prop_4
            (JsSyntax.full_descriptor_some
               (JsSyntax.attributes_data_of
                  (JsSyntaxAux.attributes_data_with_value Ad v)))) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_3
            (JsSyntax.full_descriptor_some (JsSyntax.attributes_data_of Ad))
            (JsSyntax.out_ter S' (JsSyntax.res_val v))) y
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_3.

Definition historical_red_spec_object_get_own_prop_args_obj_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (lmap : JsSyntax.object_loc) (A : JsSyntax.attributes)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_args_obj_get_own_prop_4
            (JsSyntax.full_descriptor_some A)) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_2 l x lmap
            (JsSyntax.full_descriptor_some A)
            (@JsSyntax.ret JsSyntax.full_descriptor S0
               JsSyntax.full_descriptor_undef)) y
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_2_undef.

Definition historical_red_spec_object_get_own_prop_args_obj_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : JsSyntax.attributes),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_args_obj_get_own_prop_4
            (JsSyntax.full_descriptor_some A))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            (JsSyntax.full_descriptor_some A))
  := @JsPrettyRules.red_spec_object_get_own_prop_args_obj_4.

Definition historical_red_spec_object_get_own_prop_string :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (y y1 : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1
            JsSyntax.builtin_get_own_prop_default l x) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_1 l x y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop_1
            JsSyntax.builtin_get_own_prop_string l x) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string.

Definition historical_red_spec_object_get_own_prop_string_1_attrs :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_1 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A)))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            (JsSyntax.full_descriptor_some A))
  := @JsPrettyRules.red_spec_object_get_own_prop_string_1_attrs.

Definition historical_red_spec_object_get_own_prop_string_1_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (y1 : JsSyntax.specret BinNums.Z)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_int32
            (JsSyntax.value_prim (JsSyntax.prim_string x))) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_2 l x y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_1 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef)) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string_1_undef.

Definition historical_red_spec_object_get_own_prop_string_2 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (k : BinNums.Z) (o1 : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number
                  (JsNumber.of_int (LibInt.my_Z_of_nat (BinInt.Z.abs_nat k))))))
         o1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_3 l x o1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_2 l x
            (@JsSyntax.ret BinNums.Z S k)) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string_2.

Definition historical_red_spec_object_get_own_prop_string_3_different :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x x' : JsSyntax.prop_name),
       not (@eq JsSyntax.prop_name x x') ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_3 l x
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x')))))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            JsSyntax.full_descriptor_undef)
  := @JsPrettyRules.red_spec_object_get_own_prop_string_3_different.

Definition historical_red_spec_object_get_own_prop_string_3_same :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (s : String.string)
         (x : JsSyntax.prop_name)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       JsCommon.object_prim_value S l
         (JsSyntax.value_prim (JsSyntax.prim_string s)) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_4 x s) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_3 l x
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string x))))) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string_3_same.

Definition historical_red_spec_object_get_own_prop_string_4 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (s : String.string)
         (y1 : JsSyntax.specret BinNums.Z)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_to_int32
            (JsSyntax.value_prim (JsSyntax.prim_string x))) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_5 s y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_4 x s) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string_4.

Definition historical_red_spec_object_get_own_prop_string_5 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string) (idx : BinNums.Z) (len : nat)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @eq nat len (String.length s) ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_6 s idx
            (LibInt.my_Z_of_nat len)) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_5 s
            (@JsSyntax.ret BinNums.Z S idx)) y
  := @JsPrettyRules.red_spec_object_get_own_prop_string_5.

Definition historical_red_spec_object_get_own_prop_string_6_outofbounds :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string) (idx len : BinNums.Z),
       @LibOrder.le BinNums.Z LibInt.le_int_inst len idx ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_string_get_own_prop_6 s idx len)
         (@JsSyntax.ret JsSyntax.full_descriptor S
            JsSyntax.full_descriptor_undef)
  := @JsPrettyRules.red_spec_object_get_own_prop_string_6_outofbounds.

Definition historical_red_spec_object_get_own_prop_string_6_inbounds :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (s : String.string) (idx len : BinNums.Z),
       @LibOrder.gt BinNums.Z
         (@LibOrder.gt_from_le BinNums.Z LibInt.le_int_inst) len idx ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_string_get_own_prop_6 s idx len)
         (@JsSyntax.ret JsSyntax.full_descriptor S0
            (JsSyntax.full_descriptor_some
               (JsSyntax.attributes_data_of
                  (JsSyntax.attributes_data_intro
                     (JsSyntax.value_prim
                        (JsSyntax.prim_string
                           (Shared.string_sub s idx
                              (LibInt.my_Z_of_nat (S O))))) false true false))))
  := @JsPrettyRules.red_spec_object_get_own_prop_string_6_inbounds.

Definition historical_red_spec_ref_get_value_value :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_value v))
         (@JsSyntax.ret JsSyntax.value S v)
  := @JsPrettyRules.red_spec_ref_get_value_value.

Definition historical_red_spec_ref_get_value_ref_a :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (r : JsSyntax.ref) (y : JsSyntax.specret JsSyntax.value),
       JsCommon.ref_is_unresolvable r ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_error_spec JsSyntax.native_error_ref) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_ref r)) y
  := @JsPrettyRules.red_spec_ref_get_value_ref_a.

Definition historical_red_spec_ref_get_value_ref_b_has_primitive_base :
       forall (v : JsSyntax.value) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (o1 : JsSyntax.out) (y : JsSyntax.specret JsSyntax.value),
       JsCommon.ref_is_property r ->
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_value v) ->
       JsCommon.ref_has_primitive_base r ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_prim_value_get v (JsSyntax.ref_name r)) o1 ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value_ref_b_1 o1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_ref r)) y
  := @JsPrettyRules.red_spec_ref_get_value_ref_b_has_primitive_base.

Definition historical_red_spec_ref_get_value_ref_b_has_not_primitive_base :
       forall (l : JsSyntax.object_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (o1 : JsSyntax.out) (y : JsSyntax.specret JsSyntax.value),
       JsCommon.ref_is_property r ->
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_value (JsSyntax.value_object l)) ->
       not (JsCommon.ref_has_primitive_base r) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get l (JsSyntax.ref_name r)) o1 ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value_ref_b_1 o1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_ref r)) y
  := @JsPrettyRules.red_spec_ref_get_value_ref_b_has_not_primitive_base.

Definition historical_red_spec_ref_get_value_ref_b_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_get_value_ref_b_1
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (@JsSyntax.ret JsSyntax.value S v)
  := @JsPrettyRules.red_spec_ref_get_value_ref_b_1.

Definition historical_red_spec_ref_get_value_ref_c :
       forall (L : JsSyntax.env_loc) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (r : JsSyntax.ref)
         (o1 : JsSyntax.out) (y : JsSyntax.specret JsSyntax.value),
       @eq JsSyntax.ref_base_type (JsSyntax.ref_base r)
         (JsSyntax.ref_base_type_env_loc L) ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_get_binding_value L
            (JsSyntax.ref_name r) (JsSyntax.ref_strict r)) o1 ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value_ref_c_1 o1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value (JsSyntax.resvalue_ref r)) y
  := @JsPrettyRules.red_spec_ref_get_value_ref_c.

Definition historical_red_spec_ref_get_value_ref_c_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_get_value_ref_c_1
            (JsSyntax.out_ter S (JsSyntax.res_val v)))
         (@JsSyntax.ret JsSyntax.value S v)
  := @JsPrettyRules.red_spec_ref_get_value_ref_c_1.

Definition historical_red_spec_expr_get_value :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (e : JsSyntax.expr) (o1 : JsSyntax.out)
         (y : JsSyntax.specret JsSyntax.value),
       JsPrettyRules.red_expr S C (JsPrettyInterm.expr_basic e) o1 ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value_1 o1) y ->
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_expr_get_value e) y
  := @JsPrettyRules.red_spec_expr_get_value.

Definition historical_red_spec_expr_get_value_1 :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (rv : JsSyntax.resvalue) (y : JsSyntax.specret JsSyntax.value),
       @JsPrettyRules.red_spec JsSyntax.value S C
         (JsPrettyInterm.spec_get_value rv) y ->
       @JsPrettyRules.red_spec JsSyntax.value S0 C
         (JsPrettyInterm.spec_expr_get_value_1
            (JsSyntax.out_ter S (JsSyntax.res_normal rv))) y
  := @JsPrettyRules.red_spec_expr_get_value_1.

Definition historical_red_spec_lexical_env_get_identifier_ref_nil :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (r : JsSyntax.ref),
       @eq JsSyntax.ref r
         (JsCommon.ref_create_value (JsSyntax.value_prim JsSyntax.prim_undef)
            x str) ->
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref
            (@nil JsSyntax.env_loc) x str) (@JsSyntax.ret JsSyntax.ref S r)
  := @JsPrettyRules.red_spec_lexical_env_get_identifier_ref_nil.

Definition historical_red_spec_lexical_env_get_identifier_ref_cons :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (lexs : JsSyntax.lexical_env)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (y : JsSyntax.specret JsSyntax.ref),
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref_1 L lexs x str)
         y ->
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref
            (@cons JsSyntax.env_loc L lexs) x str) y
  := @JsPrettyRules.red_spec_lexical_env_get_identifier_ref_cons.

Definition historical_red_spec_lexical_env_get_identifier_ref_cons_1 :
       forall (o1 : JsSyntax.out) (S : JsSyntax.state)
         (C : JsSyntax.execution_ctx) (L : JsSyntax.env_loc)
         (lexs : JsSyntax.lexical_env) (x : JsSyntax.prop_name)
         (str : JsSyntax.strictness_flag) (y : JsSyntax.specret JsSyntax.ref),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_env_record_has_binding L x) o1 ->
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref_2 L lexs x str
            o1) y ->
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref_1 L lexs x str)
         y
  := @JsPrettyRules.red_spec_lexical_env_get_identifier_ref_cons_1.

Definition historical_red_spec_lexical_env_get_identifier_ref_cons_2_true :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (lexs : JsSyntax.lexical_env)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (S : JsSyntax.state) (r : JsSyntax.ref),
       @eq JsSyntax.ref r (JsCommon.ref_create_env_loc L x str) ->
       @JsPrettyRules.red_spec JsSyntax.ref S0 C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref_2 L lexs x str
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool true)))))
         (@JsSyntax.ret JsSyntax.ref S r)
  := @JsPrettyRules.red_spec_lexical_env_get_identifier_ref_cons_2_true.

Definition historical_red_spec_lexical_env_get_identifier_ref_cons_2_false :
       forall (S0 : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (L : JsSyntax.env_loc) (lexs : JsSyntax.lexical_env)
         (x : JsSyntax.prop_name) (str : JsSyntax.strictness_flag)
         (S : JsSyntax.state) (y : JsSyntax.specret JsSyntax.ref),
       @JsPrettyRules.red_spec JsSyntax.ref S C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref lexs x str) y ->
       @JsPrettyRules.red_spec JsSyntax.ref S0 C
         (JsPrettyInterm.spec_lexical_env_get_identifier_ref_2 L lexs x str
            (JsSyntax.out_ter S
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_bool false))))) y
  := @JsPrettyRules.red_spec_lexical_env_get_identifier_ref_cons_2_false.

Definition historical_red_spec_error_spec :
       forall (T : Type) (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ne : JsSyntax.native_error) (o1 : JsSyntax.out)
         (y : JsSyntax.specret T),
       JsPrettyRules.red_expr S C (JsPrettyInterm.spec_error ne) o1 ->
       @JsPrettyRules.red_spec T S C (JsPrettyInterm.spec_error_spec_1 o1) y ->
       @JsPrettyRules.red_spec T S C (JsPrettyInterm.spec_error_spec ne) y
  := @JsPrettyRules.red_spec_error_spec.

Definition historical_red_spec_object_get_prop :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (B : JsSyntax.builtin_get_prop)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsCommon.object_method JsSyntax.builtin_get_prop
         JsSyntax.object_get_prop_ S l B ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_1 B l x) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop l x) y
  := @JsPrettyRules.red_spec_object_get_prop.

Definition historical_red_spec_object_get_prop_1_default :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (y1 y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_own_prop l x) y1 ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_2 l x y1) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_1
            JsSyntax.builtin_get_prop_default l x) y
  := @JsPrettyRules.red_spec_object_get_prop_1_default.

Definition historical_red_spec_object_get_prop_2_not_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (A : JsSyntax.attributes),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_object_get_prop_2 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               (JsSyntax.full_descriptor_some A)))
         (@JsSyntax.ret JsSyntax.full_descriptor S
            (JsSyntax.full_descriptor_some A))
  := @JsPrettyRules.red_spec_object_get_prop_2_not_undef.

Definition historical_red_spec_object_get_prop_2_undef :
       forall (S0 S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (vproto : JsSyntax.value)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       JsCommon.object_proto S l vproto ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_3 l x vproto) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S0 C
         (JsPrettyInterm.spec_object_get_prop_2 l x
            (@JsSyntax.ret JsSyntax.full_descriptor S
               JsSyntax.full_descriptor_undef)) y
  := @JsPrettyRules.red_spec_object_get_prop_2_undef.

Definition historical_red_spec_object_get_prop_3_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_3 l x
            (JsSyntax.value_prim JsSyntax.prim_null))
         (JsPrettyInterm.dret S JsSyntax.full_descriptor_undef)
  := @JsPrettyRules.red_spec_object_get_prop_3_null.

Definition historical_red_spec_object_get_prop_3_not_null :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (x : JsSyntax.prop_name)
         (lproto : JsSyntax.object_loc)
         (y : JsSyntax.specret JsSyntax.full_descriptor),
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop lproto x) y ->
       @JsPrettyRules.red_spec JsSyntax.full_descriptor S C
         (JsPrettyInterm.spec_object_get_prop_3 l x
            (JsSyntax.value_object lproto)) y
  := @JsPrettyRules.red_spec_object_get_prop_3_not_null.

Definition historical_red_spec_function_apply_get_args_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (array : JsSyntax.object_loc) (index n : BinNums.Z),
       not
         (@LibOrder.lt BinNums.Z
            (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) index n) ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args array index n)
         (@JsSyntax.ret (list JsSyntax.value) S (@nil JsSyntax.value))
  := @JsPrettyRules.red_spec_function_apply_get_args_false.

Definition historical_red_spec_function_apply_get_args_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (array : JsSyntax.object_loc) (index n : BinNums.Z)
         (o : JsSyntax.out) (y : JsSyntax.specret (list JsSyntax.value)),
       @LibOrder.lt BinNums.Z
         (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) index n ->
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int index)))) o ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args_1 array index n o)
         y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args array index n) y
  := @JsPrettyRules.red_spec_function_apply_get_args_true.

Definition historical_red_spec_function_apply_get_args_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (array : JsSyntax.object_loc) (index n : BinNums.Z)
         (sindex : JsSyntax.prop_name) (o : JsSyntax.out)
         (y : JsSyntax.specret (list JsSyntax.value)),
       JsPrettyRules.red_expr S' C
         (JsPrettyInterm.spec_object_get array sindex) o ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S' C
         (JsPrettyInterm.spec_function_proto_apply_get_args_2 array index n o)
         y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args_1 array index n
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string sindex))))) y
  := @JsPrettyRules.red_spec_function_apply_get_args_1.

Definition historical_red_spec_function_apply_get_args_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (array : JsSyntax.object_loc) (index n : BinNums.Z)
         (v : JsSyntax.value) (y1 y : JsSyntax.specret (list JsSyntax.value)),
       @JsPrettyRules.red_spec (list JsSyntax.value) S' C
         (JsPrettyInterm.spec_function_proto_apply_get_args array
            (BinInt.Z.add index (BinNums.Zpos BinNums.xH)) n) y1 ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S' C
         (JsPrettyInterm.spec_function_proto_apply_get_args_3 v y1) y ->
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args_2 array index n
            (JsSyntax.out_ter S' (JsSyntax.res_val v))) y
  := @JsPrettyRules.red_spec_function_apply_get_args_2.

Definition historical_red_spec_function_apply_get_args_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (v : JsSyntax.value) (lv : list JsSyntax.value),
       @JsPrettyRules.red_spec (list JsSyntax.value) S C
         (JsPrettyInterm.spec_function_proto_apply_get_args_3 v
            (@JsSyntax.ret (list JsSyntax.value) S' lv))
         (@JsSyntax.ret (list JsSyntax.value) S' (@cons JsSyntax.value v lv))
  := @JsPrettyRules.red_spec_function_apply_get_args_3.

Definition historical_red_spec_function_bind_length_true :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (target : JsSyntax.object_loc) (A : list JsSyntax.value)
         (y : JsSyntax.specret BinNums.Z),
       @JsCommon.object_method JsSyntax.class_name JsSyntax.object_class_ S
         target
         (String.String
            (Ascii.Ascii false true true false false false true false)
            (String.String
               (Ascii.Ascii true false true false true true true false)
               (String.String
                  (Ascii.Ascii false true true true false true true false)
                  (String.String
                     (Ascii.Ascii true true false false false true true false)
                     (String.String
                        (Ascii.Ascii false false true false true true true
                           false)
                        (String.String
                           (Ascii.Ascii true false false true false true true
                              false)
                           (String.String
                              (Ascii.Ascii true true true true false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii false true true true false true
                                    true false) String.EmptyString)))))))) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_1 target A) y ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length target A) y
  := @JsPrettyRules.red_spec_function_bind_length_true.

Definition historical_red_spec_function_bind_length_false :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (target : JsSyntax.object_loc) (A : list JsSyntax.value)
         (class : JsSyntax.class_name),
       @JsCommon.object_method JsSyntax.class_name JsSyntax.object_class_ S
         target class ->
       not
         (@eq JsSyntax.class_name class
            (String.String
               (Ascii.Ascii false true true false false false true false)
               (String.String
                  (Ascii.Ascii true false true false true true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true false false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii true false false true false true
                                 true false)
                              (String.String
                                 (Ascii.Ascii true true true true false true
                                    true false)
                                 (String.String
                                    (Ascii.Ascii false true true true false
                                       true true false) String.EmptyString))))))))) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length target A)
         (@JsSyntax.ret BinNums.Z S BinNums.Z0)
  := @JsPrettyRules.red_spec_function_bind_length_false.

Definition historical_red_spec_function_bind_length_1 :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (target : JsSyntax.object_loc) (A : list JsSyntax.value)
         (o1 : JsSyntax.out) (y : JsSyntax.specret BinNums.Z),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_object_get target
            (String.String
               (Ascii.Ascii false false true true false true true false)
               (String.String
                  (Ascii.Ascii true false true false false true true false)
                  (String.String
                     (Ascii.Ascii false true true true false true true false)
                     (String.String
                        (Ascii.Ascii true true true false false true true
                           false)
                        (String.String
                           (Ascii.Ascii false false true false true true true
                              false)
                           (String.String
                              (Ascii.Ascii false false false true false true
                                 true false) String.EmptyString))))))) o1 ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_2 A o1) y ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_1 target A) y
  := @JsPrettyRules.red_spec_function_bind_length_1.

Definition historical_red_spec_function_bind_length_2 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (A : list JsSyntax.value) (y y1 : JsSyntax.specret BinNums.Z)
         (n : JsNumber.number),
       @JsPrettyRules.red_spec BinNums.Z S' C
         (JsPrettyInterm.spec_to_int32
            (JsSyntax.value_prim (JsSyntax.prim_number n))) y1 ->
       @JsPrettyRules.red_spec BinNums.Z S' C
         (JsPrettyInterm.spec_function_proto_bind_length_3 y1 A) y ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_2 A
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_number n))))) y
  := @JsPrettyRules.red_spec_function_bind_length_2.

Definition historical_red_spec_function_bind_length_3_zero :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ilen : BinNums.Z) (A : list JsSyntax.value),
       @LibOrder.lt BinNums.Z
         (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) ilen
         (LibInt.my_Z_of_nat (@LibList.length JsSyntax.value A)) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_3
            (@JsSyntax.ret BinNums.Z S' ilen) A)
         (@JsSyntax.ret BinNums.Z S' BinNums.Z0)
  := @JsPrettyRules.red_spec_function_bind_length_3_zero.

Definition historical_red_spec_function_bind_length_3_L :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (ilen : BinNums.Z) (A : list JsSyntax.value),
       not
         (@LibOrder.lt BinNums.Z
            (@LibOrder.lt_from_le BinNums.Z LibInt.le_int_inst) ilen
            (LibInt.my_Z_of_nat (@LibList.length JsSyntax.value A))) ->
       @JsPrettyRules.red_spec BinNums.Z S C
         (JsPrettyInterm.spec_function_proto_bind_length_3
            (@JsSyntax.ret BinNums.Z S' ilen) A)
         (@JsSyntax.ret BinNums.Z S'
            (BinInt.Z.sub ilen
               (LibInt.my_Z_of_nat (@LibList.length JsSyntax.value A))))
  := @JsPrettyRules.red_spec_function_bind_length_3_L.

Definition historical_red_spec_call_array_proto_join_vtsfj :
       forall (S : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (index : BinNums.Z)
         (o : JsSyntax.out) (y : JsSyntax.specret String.string),
       JsPrettyRules.red_expr S C
         (JsPrettyInterm.spec_to_string
            (JsSyntax.value_prim
               (JsSyntax.prim_number (JsNumber.of_int index)))) o ->
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_1 l o) y ->
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj l index) y
  := @JsPrettyRules.red_spec_call_array_proto_join_vtsfj.

Definition historical_red_spec_call_array_proto_join_vtsfj_1 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (prop : JsSyntax.prop_name)
         (o : JsSyntax.out) (y : JsSyntax.specret String.string),
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_object_get l prop) o ->
       @JsPrettyRules.red_spec String.string S' C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_2 l o) y ->
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_1 l
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string prop))))) y
  := @JsPrettyRules.red_spec_call_array_proto_join_vtsfj_1.

Definition historical_red_spec_call_array_proto_join_vtsfj_2_undef_null :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value),
       or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))
         (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null)) ->
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_2 l
            (JsSyntax.out_ter S' (JsSyntax.res_val v)))
         (@JsSyntax.ret String.string S' String.EmptyString)
  := @JsPrettyRules.red_spec_call_array_proto_join_vtsfj_2_undef_null.

Definition historical_red_spec_call_array_proto_join_vtsfj_2_other :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx)
         (l : JsSyntax.object_loc) (v : JsSyntax.value)
         (o : JsSyntax.out) (y : JsSyntax.specret String.string),
       not
         (or (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_undef))
            (@eq JsSyntax.value v (JsSyntax.value_prim JsSyntax.prim_null))) ->
       JsPrettyRules.red_expr S' C (JsPrettyInterm.spec_to_string v) o ->
       @JsPrettyRules.red_spec String.string S' C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_3 o) y ->
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_2 l
            (JsSyntax.out_ter S' (JsSyntax.res_val v))) y
  := @JsPrettyRules.red_spec_call_array_proto_join_vtsfj_2_other.

Definition historical_red_spec_call_array_proto_join_vtsfj_3 :
       forall (S S' : JsSyntax.state) (C : JsSyntax.execution_ctx),
       JsSyntax.object_loc ->
       forall s : String.string,
       @JsPrettyRules.red_spec String.string S C
         (JsPrettyInterm.spec_call_array_proto_join_vtsfj_3
            (JsSyntax.out_ter S'
               (JsSyntax.res_val
                  (JsSyntax.value_prim (JsSyntax.prim_string s)))))
         (@JsSyntax.ret String.string S' s)
  := @JsPrettyRules.red_spec_call_array_proto_join_vtsfj_3.
