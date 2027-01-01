import JPreservationPaired

/-!
Existence for all segments. The typed post-state is an input operand
only for resume and cleanup. Every source segment uses the original
state, whose existing typed witness suffices.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s : E .t_state} {c : E .t_execution_ctx} {a : Ty} {e t r : T}

theorem Segment.admits (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t) :
    Admits (.run s.val c.val a e) := by
  cases p with
  | atom h =>
    obtain ⟨expr,w,eq,_,pair⟩ := h.run hs hc
    exact ⟨.expr s c expr (F.out_ter_2 s w),congrArg (Command.run _ _ _) eq,pair⟩
  | empty b =>
    let cond : E .t_bool := ⟨flag b,flag_typed b⟩
    refine ⟨.prog s c (F.prog_intro_2 cond F.nil_0) (F.out_ter_2 s F.resvalue_empty_0),
      ?_,fun _ => .red_prog_nil _ _ _,fun _ => .red_prog_nil _ _ _⟩
    change Command.run _ _ _ (op {} "prog_intro" [flag b,op {} "nil" []]) = _
    have nil : op {} "nil" [] = nilV := compute_eq r321 rfl rfl
    have ok := both_ok (Primitive.clean (.boolean b)) (Source.clean (Source.nil (a := .t_element)))
    rw [nil,node_eq r445 ok]
  | debuggerStmt =>
    refine ⟨.stat s c F.stat_debugger_0 (F.out_ter_2 s F.res_empty_0),
      ?_,fun _ => .red_stat_debugger _ _,fun _ => .red_stat_debugger _ _⟩
    change Command.run _ _ _ (op {} "stat_debugger" []) = _
    exact congrArg (Command.run _ _ _) (node_eq (k := "stat_debugger") (xs := []) r909 rfl)
  | @stopped l hl =>
    let target : E .t_label := ⟨l,hl.typed⟩
    refine ⟨.stat s c (F.stat_break_1 target) (F.out_ter_2 s (F.res_break_1 target)),
      ?_,fun _ => .red_stat_break _ _ _,fun _ => .red_stat_break _ _ _⟩
    change Command.run _ _ _ (op {} "stat_break" [l]) = _
    rw [node_eq r907 (single_ok hl.clean)]
  | @continued l hl =>
    let target : E .t_label := ⟨l,hl.typed⟩
    refine ⟨.stat s c (F.stat_continue_1 target) (F.out_ter_2 s (F.res_continue_1 target)),
      ?_,fun _ => .red_stat_continue _ _ _,fun _ => .red_stat_continue _ _ _⟩
    change Command.run _ _ _ (op {} "stat_continue" [l]) = _
    rw [node_eq r908 (single_ok hl.clean)]
  | returned =>
    refine ⟨.stat s c (F.stat_return_1 F.None_0) (F.out_ter_2 s (F.res_return_1 F.undef_0)),
      ?_,fun _ => .red_stat_return_none _ _,fun _ => .red_stat_return_none _ _⟩
    change Command.run _ _ _ (op {} "stat_return" [op {} "None" []]) = _
    have none : op {} "None" [] = absent := node_eq r69 rfl
    rw [none,node_eq r936 (single_ok (Source.clean (Source.none (a := .t_expr))))]
  | returnExpr h =>
    obtain ⟨expr,w,rfl,_,d⟩ := h.fetch hs hc
    refine ⟨.stat s c (F.stat_return_1 (F.Some_1 expr)) (F.out_ter_2 s (F.res_return_1 w)),?_,
      fun cfg => .red_stat_return_some _ _ _ _ _ (d.reference cfg) (.red_stat_return_1 _ _ _ _),
      fun cfg => .red_stat_return_some _ _ _ _ _ (d.execution cfg) (.red_stat_return_1 _ _ _ _)⟩
    change Command.run _ _ _ (op {} "stat_return" [op {} "Some" [expr.val]]) = _
    have some : op {} "Some" [expr.val] = present expr.val := node_eq r70 (single_ok h.source.clean)
    rw [some,node_eq r936 (single_ok (Source.clean (.some h.source)))]
  | throwExpr h =>
    obtain ⟨expr,w,rfl,_,d⟩ := h.fetch hs hc
    refine ⟨.stat s c (F.stat_throw_1 expr) (F.out_ter_2 s (F.res_throw_1 w)),?_,
      fun cfg => .red_stat_throw _ _ _ _ _ (d.reference cfg) (.red_stat_throw_1 _ _ _ _),
      fun cfg => .red_stat_throw _ _ _ _ _ (d.execution cfg) (.red_stat_throw_1 _ _ _ _)⟩
    change Command.run _ _ _ (op {} "stat_throw" [expr.val]) = _
    rw [node_eq r960 (single_ok h.source.clean)]
  | eval h =>
    obtain ⟨expr,w,rfl,_,d⟩ := h.fetch hs hc
    refine ⟨.stat s c (F.stat_expr_1 expr) (F.out_ter_2 s w),?_,
      fun cfg => .red_stat_expr _ _ _ _ _ (d.reference cfg) (.red_stat_expr_1 _ _ _ _),
      fun cfg => .red_stat_expr _ _ _ _ _ (d.execution cfg) (.red_stat_expr_1 _ _ _ _)⟩
    change Command.run _ _ _ (op {} "stat_expr" [expr.val]) = _
    rw [node_eq r918 (single_ok h.source.clean)]
  | @returnValue v hv =>
    let w : E .t_value := ⟨v,hv.typed⟩
    refine ⟨.stat s c (F.stat_return_1_1 (F.ret_2 s w)) (F.out_ter_2 s (F.res_return_1 w)),?_,
      fun _ => .red_stat_return_1 _ _ _ _,fun _ => .red_stat_return_1 _ _ _ _⟩
    have ok := reply_code hs hv
    change Command.run _ _ _ (op {} "stat_return_1" [(F.ret_2 s w).val]) = _
    rw [ret_value (w := w) hs hv,node_eq r937 (single_ok (ok.clean hs))]
  | @throwValue v hv =>
    let w : E .t_value := ⟨v,hv.typed⟩
    refine ⟨.stat s c (F.stat_throw_1_1 (F.ret_2 s w)) (F.out_ter_2 s (F.res_throw_1 w)),?_,
      fun _ => .red_stat_throw_1 _ _ _ _,fun _ => .red_stat_throw_1 _ _ _ _⟩
    have ok := reply_code hs hv
    change Command.run _ _ _ (op {} "stat_throw_1" [(F.ret_2 s w).val]) = _
    rw [ret_value (w := w) hs hv,node_eq r961 (single_ok (ok.clean hs))]
  | @evaluated v hv =>
    let w : E .t_value := ⟨v,hv.typed⟩
    refine ⟨.stat s c (F.stat_expr_1_1 (F.ret_2 s w)) (F.out_ter_2 s (w)),?_,
      fun _ => .red_stat_expr_1 _ _ _ _,fun _ => .red_stat_expr_1 _ _ _ _⟩
    have ok := reply_code hs hv
    change Command.run _ _ _ (op {} "stat_expr_1" [(F.ret_2 s w).val]) = _
    rw [ret_value (w := w) hs hv,node_eq r919 (single_ok (ok.clean hs))]
  | @resume _ v ht l hv =>
    let after : E .t_state := ⟨t,typed⟩
    let normal : E .t_resvalue := ⟨v,hv.typed ht⟩
    let out := F.out_ter_2 after normal
    refine ⟨.expr s c (F.spec_returns_1 out) out,?_,
      fun _ => .red_spec_returns _ _ _,fun _ => .red_spec_returns _ _ _⟩
    have ok := (out_code ht l hv).clean hs
    have run : out.val = normalOut t v := emit_normal ht hv
    change Command.run _ _ _ (op {} "spec_returns" [out.val]) = _
    rw [run,node_eq r856 (single_ok ok)]
  | @cleanup _ _ v saved ht l hv =>
    let after : E .t_state := ⟨t,typed⟩
    let prior : E .t_res := ⟨r,saved.typed hs⟩
    let normal : E .t_resvalue := ⟨v,hv.typed ht⟩
    let out := F.out_ter_2 after normal
    refine ⟨.stat s c (F.stat_try_5_2 prior out) (F.out_ter_2 after prior),?_,
      fun _ => .red_stat_try_5_finally_result _ _ _ _ _,
      fun _ => .red_stat_try_5_finally_result _ _ _ _ _⟩
    have ok := (out_code ht l hv).clean hs
    have run : out.val = normalOut t v := emit_normal ht hv
    change Command.run _ _ _ (op {} "stat_try_5" [r,out.val]) = _
    rw [run,node_eq r967 (both_ok (saved.clean hs) ok)]

theorem Segment.source_witness (p : Segment s.val c.val a e s.val r)
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    Admits (.run s.val c.val a e) := p.admits hs hc s.property


end JsProof.JSCert.Typed.Invariant.Window
