import JSourceRefFollow
import JSiteDataAccessThis

/-! A closed expression in the call context of a fresh boxed String.
    The key length is the ECMAScript string condition on names. The
    right operand belongs to the ES5 literal grammar. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

structure StringAccess where
  job : StringWrite
  bound : job.word.length ≤ 9007199254740991
  syntaxTree : T
  literal : Window.Literal syntaxTree (.val (.primitive job.value))

def StringAccess.lhs (p : StringAccess) :=
  F.expr_access_2 F.expr_this_0 (F.expr_literal_1 (F.literal_string_1 p.job.key))

def StringAccess.rhs (p : StringAccess) :=
  F.expr_literal_1 ⟨p.syntaxTree,p.literal.typed⟩

def StringAccess.source (p : StringAccess) := F.expr_assign_3 p.lhs F.None_0 p.rhs

def StringAccess.environment (p : StringAccess) (mode : Bool) := StringRef.context p.job mode

def StringAccess.Old (p : StringAccess) (cfg : Input) (mode : Bool) (out : E .t_out) :=
  Execution.Derives cfg (.expr p.job.before (p.environment mode) p.source out)

def StringAccess.Run (p : StringAccess) (cfg : Input) (mode enabled : Bool) (out : E .t_out) :=
  StringRef.Expression p.job cfg p.job.before (p.environment mode) p.lhs p.rhs mode enabled out

theorem StringAccess.right_code (p : StringAccess) :
    p.rhs.val = .node "expr_literal" [p.syntaxTree] :=
  node_eq r256 (single_ok p.literal.source.clean)

theorem StringAccess.left_code (p : StringAccess) :
    p.lhs.val = .node "expr_access" [atom "expr_this",
      .node "expr_literal" [.node "literal_string" [units p.job.word]]] :=
  PropertyRef.this_code (k:=p.job.key) rfl

theorem StringAccess.target (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) :
    Local.Target cfg p.job.before (p.environment mode) p.lhs.val p.job.before
      (StringRef.slot p.job mode).val := by
  rw [StringRef.target]
  exact PropertyRef.this_target (k:=p.job.key) project p.job.heap.state (StringRef.live p.job mode)
    (StringRef.receiver p.job mode) (StringRef.strict p.job mode) rfl ⟨p.job.name,p.bound⟩

theorem StringAccess.evaluate (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) :
    Local.Evaluation cfg p.job.before (p.environment mode) p.rhs.val p.job.before
      (StringRef.rhs p.job).val := by
  rw [p.right_code,StringRef.rhs,StringPut.value]
  exact Local.evaluated p.job.heap.state (StringRef.live p.job mode) project (.literal p.literal)

theorem StringAccess.form (p : StringAccess) :
    p.source.val = .node "expr_assign"
      [.node "expr_access" [atom "expr_this",
        .node "expr_literal" [.node "literal_string" [units p.job.word]]],
        absent,.node "expr_literal" [p.syntaxTree]] := by
  have key : p.lhs.val.ok = true := by
    rw [p.left_code]
    simp [atom,units,T.ok]
  have value : p.rhs.val.ok = true := by
    rw [p.right_code,T.ok]
    exact single_ok p.literal.source.clean
  rw [StringAccess.source,Local.assign_eq (lhs:=p.lhs) (rhs:=p.rhs) key value,
    Local.assign,p.left_code,p.right_code]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.right_code
#print axioms JsProof.JSCert.Source.StringAccess.left_code
#print axioms JsProof.JSCert.Source.StringAccess.target
#print axioms JsProof.JSCert.Source.StringAccess.evaluate
#print axioms JsProof.JSCert.Source.StringAccess.form
