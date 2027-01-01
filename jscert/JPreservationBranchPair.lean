import JPreservationBoolean

/-!
Build an actual two-stage GetValue and conversion in both relations.
Conversion starts in the store delivered by the first request. This
constructor also works when a non-atomic expression changes the store.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

abbrev Expr := E .t_expr
abbrev V := E .t_value
abbrev Receipt := E (.reply .t_value)

def bit (b : Bool) : E .t_bool := ⟨flag b,flag_typed b⟩

def receipt (s : St) (b : Bool) : Receipt := F.vret_2 s (bit b)

theorem receipt_eq {s : St} (hs : StateOK s.val) (b : Bool) :
    (receipt s b).val = answer s.val (flag b) := by
  change op {} "vret" [s.val,op {} "value_prim" [op {} "prim_bool" [flag b]]] = _
  rw [to_value,return_flag hs]

variable {s t : St} {c : Ctx} {p : Expr} {w : V}

theorem convert_pair (value : Value t.val w.val) :
    Paired (.expr t c (F.alt0 F.spec_to_boolean_0 w) (F.out_ter_2 t (bit (truth w.val)))) := by
  have input : F.alt0 F.spec_to_boolean_0 w = F.spec_to_boolean_1 w := by
    apply Subtype.ext
    change op {} "apply" [F.spec_to_boolean_0.val,w.val] = op {} "spec_to_boolean" [w.val]
    rw [callable,invoke value,node_eq r864 (single_ok value.clean)]
  have guard : bit (truth w.val) = F.convert_value_to_boolean_1 w := Subtype.ext (convert value).symm
  rw [input]
  exact ⟨fun _ => .red_spec_to_boolean _ _ _ _ guard,
    fun _ => .red_spec_to_boolean _ _ _ _ guard⟩

theorem continue_pair (value : Value t.val w.val) :
    Paired (.spec s c (F.spec_expr_get_value_conv_1_2 F.spec_to_boolean_0 (F.ret_2 t w))
      (receipt t (truth w.val))) := by
  have invocation := convert_pair (c := c) value
  constructor
  · exact fun cfg => .red_spec_expr_get_value_conv_1 _ _ _ _ _ _ _ (invocation.reference cfg)
      (.red_spec_expr_get_value_conv_2 _ _ _ (bit (truth w.val)))
  · exact fun cfg => .red_spec_expr_get_value_conv_1 _ _ _ _ _ _ _ (invocation.execution cfg)
      (.red_spec_expr_get_value_conv_2 _ _ _ (bit (truth w.val)))

theorem evaluate_pair (value : Value t.val w.val)
    (fetch : Paired (.spec s c (F.spec_expr_get_value_1 p) (F.ret_2 t w))) :
    Paired (.spec s c (F.spec_expr_get_value_conv_2 F.spec_to_boolean_0 p)
      (receipt t (truth w.val))) := by
  have tail := continue_pair (s := s) (c := c) value
  exact ⟨fun cfg => .red_spec_expr_get_value_conv _ _ _ _ _ _ (fetch.reference cfg) (tail.reference cfg),
    fun cfg => .red_spec_expr_get_value_conv _ _ _ _ _ _ (fetch.execution cfg) (tail.execution cfg)⟩

theorem request_eq (source : Source .t_expr p.val) :
    (F.spec_expr_get_value_conv_2 F.spec_to_boolean_0 p).val = request p.val := by
  change op {} "spec_expr_get_value_conv" [F.spec_to_boolean_0.val,p.val] = _
  rw [callable,node_eq r726 (both_ok conversion_clean source.clean)]
  rfl

theorem request_code {s x : T} (source : Source .t_expr x) :
    Code s (.request .t_value) (request x) :=
  .node (.group23 .spec_expr_get_value_conv_2) r726
    (.args (.node (.group27 .spec_to_boolean_0) r863 .noArgs) (.args (.source source) .noArgs))

end JsProof.JSCert.Typed.Invariant.Branch
