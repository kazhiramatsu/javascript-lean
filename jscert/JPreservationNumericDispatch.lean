import JPreservationNumericTwice
import JPreservationNumericOpcode

/-!
Dispatch by inversion of all executions at expr_binary_op_3. The
arithmetic and less-than successors have different conversions.
No uniqueness or determinism premise for the parent is used.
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

variable {k : Opcode}

inductive Next (cfg : Input) (st : St) (cx : Ctx)
    (k : Opcode) (x y : Number) (out : Out) : Prop where
  | pure (fn : E .t_math) (r : Reply)
      (allowed : k.name ∈ maths) (spelling : fn.val = atom k.name)
      (conversion : Execution.Derives cfg (.spec st cx
        (F.spec_convert_twice_2 (F.spec_to_number_1 (value x)) (F.spec_to_number_1 (value y))) r))
      (apply : Execution.Derives cfg (.expr st cx (F.expr_puremath_op_1_2 fn r) out)) :
      Next cfg st cx k x y out
  | compare (less : k = .lt)
      (compare : Execution.Derives cfg (.expr st cx
        (F.expr_inequality_op_1_4 (Branch.bit false) (Branch.bit false) (value x) (value y)) out)) :
      Next cfg st cx k x y out

theorem dispatch (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_binary_op_3" [k.raw,num x,num y]) :
    Next cfg st cx k x y out := by
  cases at_expr_binary_op_3 run code (quiet rfl) with
  | red_expr_puremath_op _ _ term fn a b r _ test conv apply =>
    obtain ⟨raw,left,right⟩ := triple (unwrap r225 code).2
    obtain ⟨allowed,clean,same⟩ := arithmetic (tag := term) (f := fn) raw test
    have shape := (Stored.typed fn.property clean).2
    rw [same] at shape
    rw [show a = value x from Subtype.ext left,show b = value y from Subtype.ext right] at conv
    exact .pure fn r allowed shape conv apply
  | red_expr_inequality_op _ _ a b term swap neg _ test compare =>
    obtain ⟨raw,left,right⟩ := triple (unwrap r225 code).2
    obtain ⟨less,sw,ne⟩ := comparison (tag := term) (swap := swap) (neg := neg) raw test
    rw [show a = value x from Subtype.ext left,show b = value y from Subtype.ext right,
      show swap = Branch.bit false from Subtype.ext sw,show neg = Branch.bit false from Subtype.ext ne]
      at compare
    exact .compare less compare
  | red_expr_shift_op b _ _ term f _ _ _ _ _ test _ _ _ =>
    exact False.elim (not_shift (tag := term) (b := b) (m := f) (triple (unwrap r225 code).2).1 test)
  | red_expr_bitwise_op _ _ term f _ _ _ _ test _ _ =>
    exact False.elim (not_bitwise (tag := term) (m := f) (triple (unwrap r225 code).2).1 test)
  | red_expr_binary_op_add =>
    exact False.elim (k.distinct (by decide) r112 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_coma =>
    exact False.elim (k.distinct (by decide) r113 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_disequal =>
    exact False.elim (k.distinct (by decide) r114 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_equal =>
    exact False.elim (k.distinct (by decide) r115 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_in_non_object =>
    exact False.elim (k.distinct (by decide) r116 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_in_object =>
    exact False.elim (k.distinct (by decide) r116 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_instanceof_non_object =>
    exact False.elim (k.distinct (by decide) r117 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_instanceof_non_instance =>
    exact False.elim (k.distinct (by decide) r117 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_instanceof_normal =>
    exact False.elim (k.distinct (by decide) r117 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_strict_disequal =>
    exact False.elim (k.distinct (by decide) r118 (triple (unwrap r225 code).2).1)
  | red_expr_binary_op_strict_equal =>
    exact False.elim (k.distinct (by decide) r119 (triple (unwrap r225 code).2).1)

end JsProof.JSCert.Typed.Invariant.Numeric
