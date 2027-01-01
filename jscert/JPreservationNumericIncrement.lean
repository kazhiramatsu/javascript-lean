import JPreservationNumericUpdateExpr
import JPreservationNumericGuard
import JPreservationNumericCounter

/-!
Increment and decrement through a current binding. The two syntactic
orders always have a common final state even when the returned results
differ. The small steps below are instances used by a bounded for-loop.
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

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

theorem Access.prepost (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (seen : holdsAt st (num x))
    {inc : Bool} (change : Update inc x y) :
    ∃ next, frame st next ∧ holdsAt next (num y) ∧
      Evaluation cfg st cx (unary true inc (Local.identifier key.val)) next (num y) ∧
      Evaluation cfg st cx (unary false inc (Local.identifier key.val)) next (num x) := by
  obtain ⟨next,put,track,after⟩ := h.replace seen y
  have loaded := h.loaded seen
  exact ⟨next,track,after,loaded.update change put true bridge,loaded.update change put false bridge⟩

def increment (v : T) := unary true true (Local.identifier v)

theorem increment_source (named : Name v) : Source .t_expr (increment v) :=
  unary_source _ _ (Local.identifier_source named)

theorem increment_typed (named : Name v) : Has .t_expr (increment v) := by
  let lhs : E .t_expr := ⟨Local.identifier v,Local.identifier_typed named⟩
  have typed := (F.expr_unary_op_2 (updateTag true true) lhs).property
  rw [unary_eq (p := lhs) true true (Local.identifier_source named).clean] at typed
  exact typed

theorem Access.next (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) {n : Nat}
    (seen : holdsAt st (num (.ofNat n))) (small : n ≤ 1) :
    ∃ next, frame st next ∧ holdsAt next (num (.ofNat (n+1))) ∧
      Evaluation cfg st cx (increment key.val) next (num (.ofNat (n+1))) := by
  have add : Update true (.ofNat n) (.ofNat (n+1)) := by
    have zero : Number.ofNat 0 = .posZero := by decide +kernel
    cases n with
    | zero => rw [zero]; exact ExactArithmetic.zero_plus_one
    | succ i =>
      have same : i = 0 := by omega
      subst i
      exact ExactArithmetic.one_plus_one
  obtain ⟨next,track,written,pre,_⟩ := h.prepost bridge seen add
  exact ⟨next,track,written,pre⟩

end JsProof.JSCert.Typed.Invariant.Numeric
