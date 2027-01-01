import JPreservationBranchCompose
import JPreservationOverride

/-!
Closed syntax examples. The bodies are arbitrary stateful effects.
Neither a second run nor the effect of the unselected arm is needed
for the generic composition theorem.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def literal (b : Bool) := F.expr_literal_1 (boolLiteral b)
def gate (b : Bool) (p : Stmt) := F.stat_if_3 (literal b) p F.None_0
def chooseArm (b : Bool) (p q : Stmt) := F.stat_if_3 (literal b) p (F.Some_1 q)

variable {cfg : Input} {s : St} {c : Ctx} {p q : Stmt} {t r u a : T}

theorem boolean_atom (c : T) (b : Bool) : Atom c (literal b).val (flag b) := by
  change Atom c (op {} "expr_literal" [.node "literal_bool" [flag b]]) _
  rw [node_eq r256 (single_ok (Source.clean (.boolLiteral b)))]
  exact .literal (.boolean b)

theorem literal_test (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) (b : Bool) :
    Test cfg s.val c.val (literal b).val s.val b := by
  have h := atomic (st := s) (cx := c) (boolean_atom c.val b) (flag_unique b) hs hc bridge
  have eq : truth (flag b) = b := by cases b <;> rfl
  rwa [eq] at h

theorem gate_effect (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg s.val c.val p.val t r) (b : Bool) :
    Effect cfg s.val c.val (gate b p).val (if b then t else s.val)
      (if b then r else result "normal" emptyRV) := by
  have test := literal_test (s := s) (c := c) bridge body.state body.context b
  change Effect _ _ _ (op {} "stat_if" [(literal b).val,p.val,absent]) _ _
  rw [node_eq r932 (three_ok test.source.clean body.source.clean
    (Source.clean (Source.none (a := .t_stat))))]
  cases b with
  | false => exact compose test (.skip body.source p.property)
  | true => exact compose test (.positive body .none absent_stat)

theorem choose_effect (bridge : Projects (Execution.Derives cfg))
    (left : Effect cfg s.val c.val p.val t r) (right : Effect cfg s.val c.val q.val u a)
    (b : Bool) : Effect cfg s.val c.val (chooseArm b p q).val
      (if b then t else u) (if b then r else a) := by
  have test := literal_test (s := s) (c := c) bridge left.state left.context b
  change Effect _ _ _ (op {} "stat_if" [(literal b).val,p.val,op {} "Some" [q.val]]) _ _
  rw [show op {} "Some" [q.val] = present q.val from node_eq r70 (single_ok right.source.clean),
    node_eq r932 (three_ok test.source.clean left.source.clean (Source.clean (.some right.source)))]
  cases b with
  | false => exact compose test (.negative left.source p.property right)
  | true => exact compose test (.positive left (.some right.source) (optional right.source q.property))

end JsProof.JSCert.Typed.Invariant.Branch
