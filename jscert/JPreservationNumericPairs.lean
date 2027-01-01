import JPreservationNumericDispatch

/-!
Numeric operands are already primitive. The two pairs of conversion
requests therefore have the same exact returned values, although they
use different conversion rules and different intermediate judgments.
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

def receipt (st : St) (x y : Number) :=
  F.ret_2 st (F.sym42 (value x) (value y))

def numbers (x y : Number) :=
  F.spec_convert_twice_2 (F.spec_to_number_1 (value x)) (F.spec_to_number_1 (value y))

def primitives (x y : Number) :=
  F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 (value x)) (F.spec_to_primitive_auto_1 (value y))

theorem returned (state : StateOK st.val) (x y : Number) :
    (receipt st x y).val = answer st.val (pair (num x) (num y)) :=
  emit_pair state (clean _) (clean _)

theorem receipt_ok (state : StateOK st.val) (x y : Number) :
    (receipt st x y).val.ok = true := by
  rw [returned state]
  simp [answer,pair,T.ok,state.clean,clean]

theorem numbers_exact (cfg : Input) (cx : Ctx) (state : StateOK st.val) (x y : Number)
    (r : Reply) :
    Execution.Derives cfg (.spec st cx (numbers x y) r) ↔ r = receipt st x y := by
  have ok (q : Number) : (T.node "spec_to_number" [num q]).ok = true := by
    simp [T.ok,clean]
  have converted := convert (cfg := cfg) (cx := cx) state (.primitive (.number x))
    state (.primitive (.number y)) (ok x) (ok y) (to_number state x) (to_number state y)
  have hit : (numbers x y).val =
      .node "spec_convert_twice" [.node "spec_to_number" [num x],.node "spec_to_number" [num y]] := by
    change op {} _ [op {} "spec_to_number" [num x],op {} "spec_to_number" [num y]] = _
    rw [node_eq r891 (single_ok (clean x)),node_eq r891 (single_ok (clean y))]
    exact node_eq r669 (both_ok (ok x) (ok y))
  rw [converted.iff hit,← returned state]
  exact Subtype.ext_iff.symm

theorem primitives_exact (cfg : Input) (cx : Ctx) (state : StateOK st.val) (x y : Number)
    (r : Reply) :
    Execution.Derives cfg (.spec st cx (primitives x y) r) ↔ r = receipt st x y := by
  have ok (q : Number) : (T.node "spec_to_primitive" [num q,absent]).ok = true := by
    simp [T.ok,clean,absent,atom]
  have prim (q : Number) :
      op {} "spec_to_primitive_auto" [num q] = .node "spec_to_primitive" [num q,absent] :=
    compute_eq r897 (single_ok (clean _)) rfl
  have converted := convert (cfg := cfg) (cx := cx) state (.primitive (.number x))
    state (.primitive (.number y)) (ok x) (ok y) (to_primitive state x) (to_primitive state y)
  have hit : (primitives x y).val = .node "spec_convert_twice"
      [.node "spec_to_primitive" [num x,absent],.node "spec_to_primitive" [num y,absent]] := by
    change op {} _ [op {} "spec_to_primitive_auto" [num x],op {} "spec_to_primitive_auto" [num y]] = _
    rw [prim,prim]
    exact node_eq r669 (both_ok (ok x) (ok y))
  rw [converted.iff hit,← returned state]
  exact Subtype.ext_iff.symm

end JsProof.JSCert.Typed.Invariant.Numeric
