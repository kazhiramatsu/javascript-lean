import JPreservationNumericPairs
import JPreservationArithmetic

/-!
Numeric operands and the concrete mathematical operation are recovered
from the typed continuation. In particular a packed pair cannot smuggle
a different number into the calculation.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

variable {f : E .t_math} {tag : E .t_binary_op} {swap neg : E .t_bool}

def asValue (v : E .t_number) : E .t_value := F.value_prim_1 (F.prim_number_1 v)

theorem pack_number (x : Number) : asValue (number x) = value x := by
  have h : F.prim_number_1 (number x) = primitive x := Subtype.ext (primitive_eq (n := number x) rfl)
  rw [asValue,h]
  exact Subtype.ext (value_eq x)

theorem unpack_number {u : E .t_number} (h : (asValue u).val = num x) : u.val = num x := by
  have eq := Forced.primitive (p := F.prim_number_1 u) (d := .number x) h
  change op {} "prim_number" [u.val] = num x at eq
  have ok := single_arg (k := "prim_number")
    (show (op {} "prim_number" [u.val]).ok = true by rw [eq]; exact clean x)
  obtain ⟨n,seen⟩ := Stored.typed u.property ok
  exact seen.trans ((primitive_eq seen).symm.trans eq)

variable {name : String}

theorem calculated {p q : E .t_number} (raw : f.val = atom name)
    (left : p.val = num x) (right : q.val = num y)
    (result : math name x y = num z) : (F.apply_3 f p q).val = num z := by
  change op {} "apply" [f.val,p.val,q.val] = _
  rw [raw,left,right]
  exact (compute_eq (v := math name x y) r83
    (three_ok (goodAtom _) (clean _) (clean _)) rfl).trans result

theorem applied_out (state : StateOK st.val) {n : E .t_number} (ok : n.val = num z) :
    (F.out_ter_2 st n).val = normalOut st.val (num z) :=
  Forced.emit state.clean (primitive_eq ok)

theorem applyShape (state : StateOK st.val) (raw : f.val = atom name) (x y : Number) :
    (F.expr_puremath_op_1_2 f (receipt st x y)).val =
      .node "expr_puremath_op_1" [atom name,answer st.val (pair (num x) (num y))] := by
  change op {} _ [f.val,(receipt st x y).val] = _
  rw [raw,node_eq r274 (both_ok (goodAtom _) (receipt_ok state _ _)),returned state]

theorem arithmetic_force (state : StateOK st.val) (result : math name x y = num z)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_puremath_op_1" [atom name,answer st.val (pair (num x) (num y))]) :
    out.val = normalOut st.val (num z) := by
  cases at_expr_puremath_op_1 run code (quiet rfl) with
  | red_expr_puremath_op_1 _ dst _ fn n a b eq =>
    obtain ⟨raw,input⟩ := pair_args (unwrap r274 code).2
    obtain ⟨store,data⟩ := read_answer input
    obtain ⟨left,right⟩ := pair_args (unwrap r42 data).2
    have v := calculated (f := fn) raw (unpack_number (u := a) left)
      (unpack_number (u := b) right) result
    rw [eq,show dst = st from Subtype.ext store]
    exact applied_out state v

theorem arithmetic_run (cfg : Input) (cx : Ctx) (state : StateOK st.val)
    (raw : f.val = atom name) (result : math name x y = num z) :
    ∃ o, o.val = normalOut st.val (num z) ∧
      Execution.Derives cfg (.expr st cx (F.expr_puremath_op_1_2 f (receipt st x y)) o) := by
  have h := calculated (p := number x) (q := number y) raw rfl rfl result
  refine ⟨_,applied_out state h,?_⟩
  unfold receipt
  rw [← pack_number x,← pack_number y]
  exact .red_expr_puremath_op_1 _ _ _ f _ (number x) (number y) rfl

end JsProof.JSCert.Typed.Invariant.Numeric
