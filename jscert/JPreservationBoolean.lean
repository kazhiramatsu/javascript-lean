import JPreservationComplete
import JPreservationInspect

/-!
Concrete Boolean conversion and the result constructors used in
JsPrettyRules.v 202–215, 1584–1586 and 4833–4844. The interpreter
specifically uses the result of GetValue before ToBoolean.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def conversion := atom "spec_to_boolean"
def request (e : T) := T.node "spec_expr_get_value_conv" [conversion,e]
def truth : T → Bool
  | .val (.primitive d) => d.truth
  | .val (.object _) => true
  | _ => false

variable {s v x a t : T} {b : Bool}

theorem callable : F.spec_to_boolean_0.val = conversion :=
  node_eq (k := "spec_to_boolean") (xs := []) r863 rfl

theorem conversion_clean : conversion.ok = true := by simp [conversion,atom,T.ok]

theorem boolean_clean (b : Bool) : (flag b).ok = true := Primitive.clean (.boolean b)

theorem flag_unique (b : Bool) : UniqueRaw (flag b) := by intro i e; cases e

theorem convert (value : Value s v) :
    op {} "convert_value_to_boolean" [v] = flag (truth v) := by
  apply compute_eq r154 (single_ok value.clean)
  cases value with
  | primitive d => cases d <;> rfl
  | object => rfl

theorem invoke (value : Value s v) :
    op {} "apply" [conversion,v] = .node "spec_to_boolean" [v] := by
  apply compute_eq r82 (both_ok conversion_clean value.clean)
  cases value with
  | primitive d => cases d <;> rfl
  | object => rfl

theorem to_value (b : Bool) :
    op {} "value_prim" [op {} "prim_bool" [flag b]] = flag b := by
  rw [compute_eq (v := flag b) r437 (single_ok (boolean_clean b)) rfl]
  exact compute_eq r1016 (single_ok (boolean_clean b)) rfl

theorem return_flag (state : StateOK s) (b : Bool) :
    op {} "vret" [s,flag b] = answer s (flag b) :=
  compute_eq r1018 (both_ok state.clean (boolean_clean b)) rfl

theorem answer_flag (state : StateOK s) (b : Bool) : (answer s (flag b)).ok = true :=
  answer_ok (x := flag b) state (.primitive (.boolean b))

theorem read_vret (eq : op {} "vret" [t,x] = answer s v) : t = s ∧ asVal x = v := by
  rw [compute_eq (v := answer t (asVal x)) r1018 (node_inputs eq) rfl] at eq
  exact pair_args (T.node.inj eq).2

theorem read_bool (eq : op {} "out_ter" [t,op {} "res_normal"
    [op {} "resvalue_value" [x]]] = normalOut s (flag b)) : t = s ∧ asVal x = flag b := by
  obtain ⟨same,raw⟩ := read_normal eq
  have clean : (asVal (op {} "resvalue_value" [x])).ok = true := by
    rw [raw]
    exact boolean_clean b
  have ok := single_arg (asVal_clean clean)
  rw [compute_eq (v := asVal x) r485 (single_ok ok) rfl,idempotent] at raw
  exact ⟨same,raw⟩

theorem read_bool_exact (eq : asVal x = flag b) : x = flag b := by
  cases x with
  | z _ => cases eq
  | _ => exact eq

end JsProof.JSCert.Typed.Invariant.Branch
