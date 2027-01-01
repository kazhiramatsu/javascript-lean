import JPreservationBranchTest
import JPreservationSequenceAbort
import JPreservationBindOps

/-!
While with a carried result, stateful tests and arbitrary bodies.
The concrete labels are the elaborated ES5 label set. In particular
unlabelled transfers target the empty label in that set.
See JsPrettyRules.v 280–338 and JsInterpreter.v 2079–2096.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

abbrev Labels := E (.seq .t_label)
abbrev Slot := E .t_resvalue
abbrev Returned := E .t_res

def loop (l e p : T) := T.node "stat_while" [l,e,p]
def head (l e p v : T) := T.node "stat_while_1" [l,e,p,v]
def guardAt (l e p v t : T) (b : Bool) :=
  T.node "stat_while_2" [l,e,p,v,answer t (flag b)]
def pending (l e p v t r : T) := T.node "stat_while_3" [l,e,p,v,done t r]
def checkContinue (l e p v r : T) := T.node "stat_while_4" [l,e,p,v,r]
def checkBreak (l e p v r : T) := T.node "stat_while_5" [l,e,p,v,r]
def checkNormal (l e p v r : T) := T.node "stat_while_6" [l,e,p,v,r]

def update (v r : T) := if r.atN 1 == emptyRV then v else r.atN 1
def targeted (l r : T) := l.args.contains (r.atN 2)
def skip (l r : T) := (r.atN 0).tag == "restype_continue" && targeted l r
def stop (l r : T) := (r.atN 0).tag == "restype_break" && targeted l r
def ordinary (r : T) := (r.atN 0).tag == "restype_normal"

inductive Mode where
  | again | exit | propagate

def mode (l r : T) :=
  if skip l r then Mode.again else if stop l r then .exit
  else if ordinary r then .again else .propagate

def follows (cfg : Input) (s c l e p v r out : T) : Prop :=
  match mode l r with
  | .again => Runs cfg s c (head l e p v) out
  | .exit => out = normalOut s v
  | .propagate => out = done s r

structure Program (l e p : T) : Prop where
  labels : Source (.seq .t_label) l
  expression : Source .t_expr e
  body : Source .t_stat p
  typedLabels : Has (.seq .t_label) l
  typedExpr : Has .t_expr e
  typedBody : Has .t_stat p

structure Ready (s c l e p v : T) : Prop extends Program l e p where
  state : StateOK s
  typed : Has .t_state s
  context : Context s c
  env : Has .t_execution_ctx c
  saved : Normal s v

variable {l e p s c t v r : T}

theorem Program.source (h : Program l e p) : Source .t_stat (loop l e p) :=
  .node rfl (.group30 .stat_while_3) r974 (.args h.labels (.args h.expression (.args h.body .noArgs)))

theorem Program.typed (h : Program l e p) : Has .t_stat (loop l e p) :=
  has_op (.group30 .stat_while_3)
    (.cons h.typedLabels (.cons h.typedExpr (.cons h.typedBody .nil)))
    (node_eq r974 (three_ok h.labels.clean h.expression.clean h.body.clean))

def Ready.st (h : Ready s c l e p v) : St := ⟨s,h.typed⟩
def Ready.cx (h : Ready s c l e p v) : Ctx := ⟨c,h.env⟩
def Ready.labs (h : Ready s c l e p v) : Labels := ⟨l,h.typedLabels⟩
def Ready.x (h : Ready s c l e p v) : Branch.Expr := ⟨e,h.typedExpr⟩
def Ready.stmt (h : Ready s c l e p v) : Stmt := ⟨p,h.typedBody⟩
def Ready.rv (h : Ready s c l e p v) : Slot := ⟨v,h.saved.typed h.state⟩
def Ready.res (h : Ready s c l e p v) (hr : Result s r) : Returned := ⟨r,hr.typed h.state⟩

theorem Ready.move (h : Ready s c l e p v) (state : StateOK t) (typed : Has .t_state t)
    (frame : Later s t) : Ready t c l e p v :=
  ⟨h.toProgram,state,typed,h.context.later frame,h.env,h.saved.later frame⟩

theorem Ready.head (h : Ready s c l e p v) :
    (F.stat_while_1_4 h.labs h.x h.stmt h.rv).val = Loop.head l e p v :=
  node_eq (k := "stat_while_1") r975
    (Catch.four_ok h.labels.clean h.expression.clean h.body.clean (h.saved.clean h.state))

theorem Ready.clean {a : T} (h : Ready s c l e p v) (ok : a.ok = true) :
    [l,e,p,v,a].all T.ok = true :=
  Catch.five_ok h.labels.clean h.expression.clean h.body.clean (h.saved.clean h.state) ok

theorem loaded (state : StateOK s) (complete : Result s r) : Normal s (r.atN 1) := by
  have project {x : T} (n : Normal s x) : Normal s (asVal x) := by
    rwa [Shape.normal_stable n state]
  cases complete with
  | normal n => exact project n
  | raised hv | returned hv => exact project (.value hv)
  | stopped saved _ | continued saved _ => exact project (Sequence.Saved.normal saved)

theorem Ready.update (h : Ready s c l e p v) (complete : Result s r) :
    Ready s c l e p (Loop.update v r) := by
  unfold Loop.update
  split
  · exact h
  · exact { h with saved := loaded h.state complete }

end JsProof.JSCert.Typed.Invariant.Loop
