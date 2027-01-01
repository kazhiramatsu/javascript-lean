import JPreservationNumericCombine
import JPreservationNumericCounter

/-!
Relate Flow's natural-number test to the binary64 comparison. The counter
can be any natural, while the threshold must be exactly representable.
At larger thresholds, rounding can erase a strict inequality.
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

def comparisonGuard (key : T) (n : Nat) :=
  combine (Local.identifier key) .lt (literal (.ofNat n))

theorem guard_syntax (named : Name v) (n : Nat) :
    Source .t_expr (comparisonGuard v n) :=
  combine_source (Local.identifier_source named) (literal_ok _) _

theorem guard_typed (named : Name v) (n : Nat) :
    Has .t_expr (comparisonGuard v n) := by
  let lhs : E .t_expr := ⟨Local.identifier v,Local.identifier_typed named⟩
  let rhs : E .t_expr := ⟨literal (.ofNat n),Script.Series.expr_typed (.number _)⟩
  have eq := combine_code (lhs := lhs) (rhs := rhs)
    (Local.identifier_source named).clean (literal_ok _).clean .lt
  have typed := (F.expr_binary_op_3 lhs Opcode.lt.term rhs).property
  rw [eq] at typed
  exact typed

theorem Access.guard (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) {n bound : Nat}
    (seen : holdsAt st (num (.ofNat n))) (exactBound : bound ≤ 2^53) :
    Branch.Test cfg st.val cx.val (comparisonGuard key.val bound) st.val (decide (n < bound)) := by
  have lhs := h.read seen
  have rhs : Evaluation cfg st cx (literal (.ofNat bound)) st (num (.ofNat bound)) :=
    Local.evaluated lhs.state lhs.context bridge (.literal (.number _))
  have less := comparison_expr bridge lhs rhs
  rw [Number.natural_lt_bound n exactBound] at less
  exact less.test bridge

theorem rounded_guard :
    (Number.ofNat (2^53)).lt (Number.ofNat (2^53+1)) ≠ decide ((2^53 : Nat) < 2^53+1) := by
  decide +kernel

end JsProof.JSCert.Typed.Invariant.Numeric
