import JPreservationNumericApply

/-!
All execution derivations of these pure binary arithmetic continuations
return the value given by Test262 arithmetic. This includes NaN, signed
zero and infinities, and requires no finite-input restriction.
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

open Test262.Compound.ArithmeticNumber (run)
open Objects.Compound (Binary)
variable {k : Opcode} {op' : Binary}

def binary (k : Opcode) (x y : Number) :=
  T.node "expr_binary_op_3" [k.raw,num x,num y]

theorem binary_eq (k : Opcode) (x y : Number) :
    (F.expr_binary_op_3_3 k.term (value x) (value y)).val = binary k x y :=
  node_eq r225 (three_ok k.source.clean (clean x) (clean y))

theorem pure_result (state : StateOK st.val) (allowed : k.name ∈ maths)
    (result : math k.name x y = num z) :
    Response cfg st cx (binary k x y) (normalOut st.val (num z)) := by
  constructor
  · let fn : E .t_math := ⟨atom k.name,.math k.name allowed⟩
    obtain ⟨o,eq,apply⟩ := arithmetic_run (f := fn) cfg cx state rfl result
    have ok : holds (F.puremath_op_2 k.term fn) := by
      change op {} "puremath_op" [k.raw,atom k.name] = yes
      rw [compute_eq (v := flag (opMatches k.raw (atom k.name) maths)) r452
        (both_ok k.source.clean (goodAtom _)) rfl]
      have test : opMatches k.raw (atom k.name) maths = true :=
        Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr allowed,beq_iff_eq.mpr rfl⟩
      rw [test]; rfl
    exact ⟨_,o,binary_eq k x y,eq,
      .red_expr_puremath_op st cx k.term fn (value x) (value y) _ _ ok
        ((numbers_exact cfg cx state x y _).mpr rfl) apply⟩
  · intro e o step code
    cases dispatch (k := k) (x := x) (y := y) step code with
    | pure fn r _ spelling conversion apply =>
      have typed := (numbers_exact cfg cx state x y r).mp conversion
      rw [typed] at apply
      exact arithmetic_force state result apply (applyShape state spelling _ _)
    | compare less _ =>
      subst k
      exact False.elim ((by decide : Opcode.lt.name ∉ maths) allowed)

inductive MathCode : Opcode → Binary → Prop where
  | mul : MathCode .mul .mul
  | div : MathCode .div .div
  | mod : MathCode .mod .mod
  | sub : MathCode .sub .sub

theorem MathCode.enabled (h : MathCode k op') :
    ExactArithmetic.Enabled op' ∧ k.name ∈ maths ∧ ExactArithmetic.tag op' = k.name := by
  cases h <;> exact ⟨by constructor,by decide,rfl⟩

theorem MathCode.evaluate (h : MathCode k op') (state : StateOK st.val)
    (value : run x y op' = some z) :
    Response cfg st cx (binary k x y) (normalOut st.val (num z)) := by
  obtain ⟨enabled,allowed,name⟩ := h.enabled
  apply pure_result state allowed
  rw [← name]
  exact (ExactArithmetic.math_iff enabled).mpr value

theorem MathCode.total (h : MathCode k op') (state : StateOK st.val)
    (x y : Number) (cfg : Input) (cx : Ctx) :
    ∃ z, run x y op' = some z ∧ Response cfg st cx (binary k x y) (normalOut st.val (num z)) := by
  have eq := ExactArithmetic.evaluated h.enabled.1 x y
  exact ⟨_,eq,h.evaluate state eq⟩

end JsProof.JSCert.Typed.Invariant.Numeric
