import JPreservationBridgeCountdownSyntax

/-!
A typed legacy tree is built before executing either test. The loop
handler is shared by the strict and global environments.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


variable {start : St}

theorem init_typed {key : E .t_string} (named : Name key.val) (x : Values.Number) :
    Has .t_stat (Numeric.declare key.val x) := by
  let item : E .t_expr := ⟨Numeric.literal x,Series.expr_typed (.number x)⟩
  have init := Local.initialized_eq (name := key) (p := item) named (Numeric.literal_ok x)
  have src : Source Local.itemType (F.sym42 key (F.Some_1 item)).val := by
    rw [init]
    exact .pair (.text named) (.some (Numeric.literal_ok x))
  have nil : (F.nil_0 : Local.Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  have decl := (F.sym47 (F.sym42 key (F.Some_1 item)) F.nil_0).property
  rw [Local.item_cons src (tail := F.nil_0) (by rw [nil]; exact .nil),init,nil] at decl
  exact has_op (.group30 .stat_var_decl_1) (.cons decl .nil)
    (node_eq r968 (single_ok (Source.clean (a := .seq Local.itemType)
      (.cons (.pair (.text named) (.some (Numeric.literal_ok x))) .nil))))

theorem test_typed {v : T} (named : Name v) :
    Has .t_expr (Numeric.subtractOne v) := by
  let left : E .t_expr := ⟨Local.identifier v,Local.identifier_typed named⟩
  let right : E .t_expr := ⟨Numeric.literal (.ofNat 1),Series.expr_typed (.number _)⟩
  have code := (F.expr_assign_3 left (F.Some_1 Numeric.Opcode.sub.term) right).property
  rw [Numeric.compound_eq (lhs := left) (rhs := right) (k := .sub)
    (Local.identifier_source named).clean (Numeric.literal_ok _).clean] at code
  exact code

theorem Program.entries (p : Program) (bridge : Projects (Execution.Derives cfg))
    {labs : Switch.Labels} (labels : Source (.seq .t_label) labs.val) :
    Series.Entries (p.items labs.val) := by
  have h : Start cfg F.state_initial_0 (Global.entry false) :=
    ⟨bridge,initial_typed_state,Global.entry_context false⟩
  have body := (p.body.block h).effect
  have loop : Loop.Program labs.val (Numeric.subtractOne p.key) (Sequence.block p.body.terms) :=
    ⟨labels,Numeric.change_ok p.named _ _,body.source,labs.property,test_typed p.named,body.statement⟩
  have init := Series.Entries.nil.push (Numeric.declare_ok p.named (.ofNat 2))
    (init_typed (key := p.label) p.named _)
  have leading := init.push (Series.eval_source p.prior.literal) (Series.eval_typed p.prior.literal)
  exact leading.push loop.source loop.typed

theorem Program.script (p : Program) (bridge : Projects (Execution.Derives cfg))
    (action : Numeric.Count cfg st cx p.label start mid post) :
    Series.Plan cfg st cx p.code post.val (result "normal" (scalar p.old)) := by
  have h : Start cfg mid cx :=
    ⟨bridge,action.first.final,action.first.context.later action.first.frame⟩
  have loop := action.effect bridge (p.body.block h).effect p.continues.1
  have remember : Loop.update emptyRV p.body.mark.result = slot p.body.mark.value :=
    Posted.remember _ _
  rw [remember] at loop
  have leading := Series.literal_normal (st := start) (cx := cx) bridge p.prior.literal
    loop.state loop.context
  have init := Series.Plan.first (st := st) (cx := cx) action.setup
  have prior := init.next (.inl rfl) leading
  rw [Sequence.empty_fill leading.result] at prior
  have plan := prior.next (saved [p.prior] _) loop
  have eq : Sequence.fill (scalar p.prior.value) (result "normal" (slot p.body.mark.value)) =
      result "normal" (scalar p.old) := by
    unfold old
    cases p.body.mark.value <;> rfl
  rw [eq] at plan
  exact plan

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
