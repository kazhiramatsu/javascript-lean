import JPreservationLoopFinite

/-!
Do-while starts at the body. The test runs in the body's post-store,
only for a normal completion or a matching continue. We reuse the
while proof's register invariant, transfer classification, and update.
JsPrettyRules.v 221–276, JsInterpreter.v 2177–2196. In JsCorrectness.v
5787ff the corresponding proof ends in an admission. Nothing here
depends on that proof.
-/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

def loop (l e p : T) := T.node "stat_do_while" [l,p,e]
def beginAt (l e p v : T) := T.node "stat_do_while_1" [l,p,e,v]
def pending (l e p v t r : T) := T.node "stat_do_while_2" [l,p,e,v,done t r]
def checkContinue (l e p v r : T) := T.node "stat_do_while_3" [l,p,e,v,r]
def checkBreak (l e p v r : T) := T.node "stat_do_while_4" [l,p,e,v,r]
def checkNormal (l e p v r : T) := T.node "stat_do_while_5" [l,p,e,v,r]
def testAt (l e p v : T) := T.node "stat_do_while_6" [l,p,e,v]
def guardAt (l e p v t : T) (b : Bool) :=
  T.node "stat_do_while_7" [l,p,e,v,answer t (flag b)]

theorem source (h : Loop.Program l e p) : Source .t_stat (loop l e p) :=
  .node rfl (.group28 .stat_do_while_3) r910 (.args h.labels (.args h.body (.args h.expression .noArgs)))

theorem typed (h : Loop.Program l e p) : Has .t_stat (loop l e p) :=
  has_op (.group28 .stat_do_while_3)
    (.cons h.typedLabels (.cons h.typedBody (.cons h.typedExpr .nil)))
    (node_eq r910 (three_ok h.labels.clean h.body.clean h.expression.clean))

theorem at_body (h : Ready s c l e p v) :
    (F.stat_do_while_1_4 h.labs h.stmt h.x h.rv).val = beginAt l e p v :=
  node_eq (k := "stat_do_while_1") r911
    (Catch.four_ok h.labels.clean h.body.clean h.expression.clean (h.saved.clean h.state))

theorem at_test (h : Ready s c l e p v) :
    (F.stat_do_while_6_4 h.labs h.stmt h.x h.rv).val = testAt l e p v :=
  node_eq (k := "stat_do_while_6") r916
    (Catch.four_ok h.labels.clean h.body.clean h.expression.clean (h.saved.clean h.state))

theorem clean {a : T} (h : Ready s c l e p v) (ok : a.ok = true) :
    [l,p,e,v,a].all T.ok = true :=
  Catch.five_ok h.labels.clean h.body.clean h.expression.clean (h.saved.clean h.state) ok

theorem pending_caught :
    caught (pending l e p v t r) = (stop l r || skip l r) := by
  change (((r.atN 0).tag == "restype_break" || (r.atN 0).tag == "restype_continue") &&
    targeted l r) = _
  unfold Loop.stop Loop.skip
  cases (r.atN 0).tag == "restype_break" <;>
    cases (r.atN 0).tag == "restype_continue" <;> cases targeted l r <;> rfl

theorem choose_eq {x : Returned} {a b : Slot} (ok : x.val.ok = true)
    (eq : a = choose (F.res_value_1 x = F.resvalue_empty_0) b (F.res_value_1 x)) :
    a.val = update b.val x.val := by
  apply Loop.choose_eq (x := x) ok
  rw [eq]
  unfold choose
  by_cases h : F.res_value_1 x = F.resvalue_empty_0 <;> simp [h]

end JsProof.JSCert.Typed.Invariant.PostLoop
