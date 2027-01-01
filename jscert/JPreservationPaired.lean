import JPreservationWitness
import JTIntro
import JExecutionIntro

/-!
Construct actual derivations in both semantics. These witnesses are
independent of the elimination of the other, competing rules.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

structure Paired (j : Judgment) : Prop where
  reference : ∀ cfg, Derives cfg j
  execution : ∀ cfg, Execution.Derives cfg j

def Admits (cmd : Command) := ∃ j, command j = cmd ∧ Paired j

variable {s : E .t_state} {c : E .t_execution_ctx} {e v : T}

theorem Atom.run (a : Atom c.val e v) (hs : StateOK s.val) (hc : Context s.val c.val) :
    ∃ (p : E .t_expr) (w : E .t_value),
      p.val = e ∧ w.val = v ∧ Paired (.expr s c p (F.out_ter_2 s w)) := by
  cases a with
  | receiver =>
    refine ⟨F.expr_this_0,F.execution_ctx_this_binding_1 c,node_eq (k := "expr_this") (xs := []) r277 rfl,?_,?_,?_⟩
    · exact compute_eq (k := "execution_ctx_this_binding") (v := c.val.atN 2) r190 (single_ok (hc.clean hs)) rfl
    · exact fun _ => .red_expr_this _ _ _ rfl
    · exact fun _ => .red_expr_this _ _ _ rfl
  | @literal l val h =>
    let lt : E .t_literal := ⟨l,h.typed⟩
    refine ⟨F.expr_literal_1 lt,F.convert_literal_to_prim_1 lt,
      node_eq (k := "expr_literal") r256 (single_ok h.source.clean),h.convert,?_,?_⟩
    · exact fun _ => .red_expr_literal _ _ _ _ rfl
    · exact fun _ => .red_expr_literal _ _ _ _ rfl

theorem read_pair (w : E .t_value) :
    Paired (.spec s c (F.spec_expr_get_value_1_1 (F.out_ter_2 s w)) (F.ret_2 s w)) := by
  constructor
  · exact fun _ => .red_spec_expr_get_value_1 _ _ _ _ _ (.red_spec_ref_get_value_value _ _ _)
  · exact fun _ => .red_spec_expr_get_value_1 _ _ _ _ _ (.red_spec_ref_get_value_value _ _ _)

theorem Atom.fetch (a : Atom c.val e v) (hs : StateOK s.val) (hc : Context s.val c.val) :
    ∃ (p : E .t_expr) (w : E .t_value),
      p.val = e ∧ w.val = v ∧ Paired (.spec s c (F.spec_expr_get_value_1 p) (F.ret_2 s w)) := by
  obtain ⟨p,w,eq,raw,run⟩ := a.run hs hc
  have next := read_pair (s := s) (c := c) w
  exact ⟨p,w,eq,raw,
    fun cfg => .red_spec_expr_get_value _ _ _ _ _ (run.reference cfg) (next.reference cfg),
    fun cfg => .red_spec_expr_get_value _ _ _ _ _ (run.execution cfg) (next.execution cfg)⟩

theorem ret_value (hs : StateOK s.val) {w : E .t_value} (hw : Value s.val w.val) :
    (F.ret_2 s w).val = answer s.val w.val :=
  compute_eq (k := "ret") (v := answer s.val w.val) r486 (both_ok hs.clean hw.clean) rfl

theorem value_out (hs : StateOK s.val) {w : E .t_value} (hw : Value s.val w.val) :
    (F.out_ter_2 s w).val = normalOut s.val w.val := by
  have out := emit_value (v := w.val) hs (by rw [Value_asVal hw]; exact hw)
  rw [Value_asVal hw] at out
  exact out

theorem Fetch.exists_exact (query : Fetch s.val c.val e v)
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    ∃ j, command j = .run s.val c.val (.request .t_value) e ∧
      produced j = answer s.val v ∧ Paired j := by
  cases query with
  | get val =>
    let w : E .t_value := ⟨v,val.typed⟩
    refine ⟨.spec s c (F.spec_get_value_1 w) (F.ret_2 s w),?_,
      ret_value (w := w) hs val,?_,?_⟩
    · have slot : (F.resvalue_value_1 w).val = v :=
        (compute_eq (k := "resvalue_value") (xs := [v]) (v := asVal v) r485 (single_ok val.clean) rfl).trans (Value_asVal val)
      change Command.run _ _ _ (op {} "spec_get_value" [(F.resvalue_value_1 w).val]) = _
      rw [slot,node_eq r762 (single_ok val.clean)]
    · exact fun _ => .red_spec_ref_get_value_value _ _ _
    · exact fun _ => .red_spec_ref_get_value_value _ _ _
  | read a =>
    obtain ⟨p,w,rfl,rfl,pair⟩ := a.fetch hs hc
    refine ⟨.spec s c (F.spec_expr_get_value_1 p) (F.ret_2 s w),?_,
      ret_value hs (a.value hc),pair⟩
    exact congrArg (Command.run _ _ _) (node_eq (k := "spec_expr_get_value") r724 (single_ok a.source.clean))
  | completed val =>
    let w : E .t_value := ⟨v,val.typed⟩
    refine ⟨.spec s c (F.spec_expr_get_value_1_1 (F.out_ter_2 s w)) (F.ret_2 s w),?_,
      ret_value (w := w) hs val,read_pair w⟩
    change Command.run _ _ _ (op {} "spec_expr_get_value_1" [(F.out_ter_2 s w).val]) = _
    rw [value_out (w := w) hs val,node_eq r725 (single_ok (normal_ok hs val))]


end JsProof.JSCert.Typed.Invariant.Window
